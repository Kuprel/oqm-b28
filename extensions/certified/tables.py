"""Expand the free-column witnesses using only integer matrix operations.

All products below round to 224 bits after summation. The free dual
vectors use 72 fractional bits and the completed vectors use 160. Lean reads the resulting little-endian
integers and checks their equations and all approximation errors.
The inverses used here are proposals. The proof does not require
them to be exact inverses.
"""
from __future__ import annotations

import hashlib
import json
import math
from types import SimpleNamespace

import numpy as np
from flint import ctx, fmpz_mat

ctx.threads = 1
SCALE = 1 << 224


def near(x, unit=SCALE):
    return (x + unit // 2) // unit


def dot(a, b):
    if a.shape[1] != b.shape[0]:
        raise ValueError("Incompatible matrix dimensions")
    if a.shape[0] * a.shape[1] * b.shape[1] < 2_000_000:
        return near(a @ b)
    p = fmpz_mat(a.tolist()) * fmpz_mat(b.tolist())
    q = np.fromiter((int(v) for v in p.entries()), dtype=object,
                    count=p.nrows() * p.ncols())
    return near(q.reshape(p.nrows(), p.ncols()))


def turn(x):
    return x.swapaxes(0, 1)


def rows(x):
    return x.reshape(-1, x.shape[-1])


def act(a, x):
    return dot(a, x.reshape(x.shape[0], -1)).reshape(len(a), *x.shape[1:])


def post(x, a):
    return turn(act(a.T, turn(x)))


def pairing(x, y):
    return dot(rows(x).T, rows(y))


def vacuum(s, x):
    out = np.zeros_like(x)
    k = int(np.argmax(s.v))
    out[k] = x[k]
    return out


class Inputs:
    def __init__(self, folder):
        self.folder = folder
        self.info = json.loads((folder / 'format.json').read_text(encoding="utf-8"))

    def get(self, key):
        shape, width, shift = self.info[key]
        b = (self.folder / key).read_bytes()
        if len(b) != width * math.prod(shape):
            raise ValueError(f"Unexpected data length for {key}")
        data = (int.from_bytes(b[j:j+width], 'little', signed=True) << shift
                for j in range(0, len(b), width))
        array = np.fromiter(data, dtype=object, count=math.prod(shape)).reshape(shape)
        return array if shape else array.item()

    def system(self, left, high):
        group = 'high' if high else 'low'
        prefix = group + str(int(left))
        fields = {k.removeprefix(prefix): self.get(k) for k in self.info if k.startswith(prefix)}
        out = SimpleNamespace(left=left, **fields)
        if not high:
            out.P = np.column_stack((out.b, *out.A))
        return out


def packed(x):
    """A slot is a nonnegative integer of 576 bits with bias 2^248."""
    bias = 1 << 248
    if int(x.min()) < -bias or int(x.max()) >= bias:
        raise ArithmeticError("Witness entry out of range")
    block = x.flat
    for j in range(0, x.size, 32768):
        yield b''.join((bias + int(v)).to_bytes(72, 'little')
                       for v in block[j:j+32768])


class Tiles:
    def __init__(self, folder, manifest):
        self.folder = folder
        self.hashes = manifest
        self.done = set()

    def write(self, name, a):
        expected_size, digest = self.hashes[name]
        if name in self.done or 72 * a.size != expected_size:
            raise ValueError(f"Duplicate or incorrectly sized table {name}")
        h = hashlib.sha256()
        if self.folder is not None:
            path = self.folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            f = path.open('wb')
        else:
            f = None
        try:
            for chunk in packed(a):
                h.update(chunk)
                if f is not None:
                    f.write(chunk)
        finally:
            if f is not None:
                f.close()
        if h.hexdigest() != digest:
            raise ValueError(f"Table mismatch for {name}")
        self.done.add(name)

    def save(self, group, key, data):
        a = rows(data)
        for j in range(0, len(a), 1680):
            self.write(f"{group}/tiles/{key}P{j:05d}.bin", a[j:j+1680])

    def many(self, group, key, **fields):
        for name, data in fields.items():
            self.save(group, key + name, data)

    def transfer(self, key, a, b, x, f):
        self.many('relay', 'r' + key, A0=a[0], A1=a[1], B0=b[0], B1=b[1],
                  X=x, F=f, Y0=act(a[0], x), Y1=act(a[1], x))


def middle(tables, tag, data, u, v):
    c = data.get("central")
    x = c[0]
    z = data.get("mixed")
    f = act(u.y, x)
    tables.transfer('C' + tag, u.A.transpose(0, 2, 1), v.A, z + f, f)
    h = post(z, v.y)
    j = post(f, v.y)
    g = h + j
    e = vacuum(u, x)
    k = post(e, v.y)
    d = pairing(k, x)
    tables.many('mist', 'mist' + tag, H=h, J=j, G=g, E=e, K=k, D=d)
    weighted = u.S[:, None, None] * g
    tables.many('rack', 'rack' + tag, A=u.A[0].T, B0=v.A[0].T, B1=v.A[1].T, G=weighted)
    for i in range(2):
        z = post(weighted, v.A[1-i])
        tables.save('rack', f'rack{tag}X{i}', z)
        tables.save('rack', f'rack{tag}Y{i}', act(u.A[0].T, z))
    return c, h, g


def edge(tables, tag, data, u, v, t, c, h, g):
    """Reconstruct the costs and the mixed transfer equations on one side."""
    hand = ('L' if t.left else 'R') + tag[0]
    if not t.left:
        c, h = c.swapaxes(1, 2), turn(h)
    x, r, s = c
    y = act(u.y, x)
    b = act(t.T.T, x)
    z = data.get('Z' + tag[1])
    tables.transfer('G' + hand, u.A, t.M, t.inj[:, :, None],
                    near(np.outer(u.b, t.seed))[:, :, None])
    tables.transfer('A' + hand, t.M.transpose(0, 2, 1), v.A, z + b, b)
    inj = act(t.inj.T, h)
    tables.many('mist', 'wing' + hand, A=t.inj.T, X=inj, D=pairing(inj, z))
    sg = u.S[:, None, None]
    e = vacuum(u, x)
    er, es = vacuum(u, r), vacuum(u, s)
    yr, ys = act(u.y, r), act(u.y, s)
    tv = act(dot(t.T, dot(t.inj.T, u.y)), x)
    extra = act(u.Z, x) if t.left else np.zeros_like(y)
    beta = (30637, 29743)[int(tag[0])]
    gamma = (432, 565)[int(tag[0])]
    q = -act(t.mu.T, y)
    if t.left:
        a0 = -tv + 4 * e - near(beta * extra + gamma * e, 100000)
        q += near((4 * SCALE - t.gamma) * e) - near(t.beta * extra)
        rest = (-4 * er, -4 * es, y, -2 * sg * yr, -2 * sg * ys, b)
    else:
        a0 = -tv + near(beta * y, 100000)
        q += near(t.beta * y)
        rest = (extra, extra, y, -2 * sg * ys, b)
    tables.many('spur', 'spur' + tag, B=t.b[None, :], Y=y, TV=tv, Z=extra, E=e,
                edge0=yr, edge1=ys, step0=er, step1=es, F=np.concatenate((a0, *rest)))
    base = post(np.concatenate((q, *rest)), v.V)
    n = len(u.b)
    base[3*n:4*n] += h
    base[-len(b):] += post(z, v.y)
    touched = [post(2 * sg * g, v.A[1-i]) for i in range(2)] if t.left else []
    k = int(np.argmax(v.v))
    compact = np.concatenate((x[:, k:k+1], r, s), axis=1)
    return base, touched, compact

def stationarity(tables, tag, data, u, v, t, base, touched, compact):
    """Evaluate one primal direction and its two multiplier contractions."""
    side = tag[1]
    lam, mu = (data.get(name + side) for name in ('lam', 'mu'))
    n, m = len(u.b), len(v.b)
    identity = np.eye(len(t.b), dtype=object) * SCALE
    off = act(identity - near(np.outer(t.v, t.b)), lam)
    small = np.zeros((2*n, 1 + 2*m, 525), dtype=object)
    small[:n] = -mu
    for i, x in enumerate(touched):
        sl = slice(1 + i*m, 1 + (i+1)*m)
        small[:, sl] += near(act(t.cont.T[:2*n], x), 2)
    tables.many('lamp', 'D' + tag, lam=lam, mu=mu, p=off-near(base, 2), z=small, c=compact)
    g = post(base - 2 * off, v.P)
    del off
    g[:len(mu)] -= 2 * mu
    for i in range(2):
        sl = slice(1 + i*m, 1 + (i+1)*m)
        g[:, sl] += 2 * act(t.A[i].T, lam)
        if touched:
            g[:n, sl] += touched[i]
            g[n:2*n, sl] -= act(u.A[0].T, touched[i])
    parity = np.r_[1, v.S, -v.S]
    g[t.S[:, None] * parity <= 0] = 0
    h = data.get('fill' + side) - near(g, 2)
    del g
    tables.many('metal', 'F' + tag, H=h, M=pairing(mu, compact))
    return h


def comparison(tables, tag, data, t, h):
    side = tag[1]
    q = data.get('Q' + side)
    tables.many('metal', 'F' + tag, Q=q, D=t.D)
    w = post(act(data.get('large' + side), h), data.get('small' + side))
    w = near(w, 1 << 64) << 64
    tables.save('metal', f'F{tag}W', w)
    u = post(w, q)
    tables.save('metal', f'F{tag}U', u)
    e = act(t.D, u)
    del u
    tables.save('metal', f'F{tag}E', e)
    tables.save('metal', f'F{tag}G', pairing(w, e))


def expand(root, manifest, destination=None, indices=(0, 1)):
    tables = Tiles(destination, manifest)
    for i in indices:
        data = Inputs(root / f'point{i}')
        u, v = (data.system(left, False) for left in (True, False))
        center = middle(tables, str(i), data, u, v)
        print(f"Radius {i}, central transfer checked", flush=True)
        for left, a, b in ((True, u, v), (False, v, u)):
            tag = f'{i}{int(left)}'
            t = data.system(left, True)
            fields = edge(tables, tag, data, a, b, t, *center)
            print(f"Block {tag}, edge equations checked", flush=True)
            h = stationarity(tables, tag, data, a, b, t, *fields)
            del fields
            print(f"Block {tag}, stationarity matrices checked", flush=True)
            comparison(tables, tag, data, t, h)
            del h
            print(f"Block {tag}, square comparison checked", flush=True)
    return tables.done

