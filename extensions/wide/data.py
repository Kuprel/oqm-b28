"""Expand a finite-chain certificate into independent Lean kernel checks."""

from extensions.depth.check import prior

cert = prior.certificates


def tensors(writer, name, data):
    """The two extension maps and their lifts to the two outside bits."""
    d, n = len(data["R"]), len(data["U"][0])
    nb = n.bit_length()-1
    su, z = 16*nb+1, d-1
    right, left, words = data["R"], data["L"], data["U"]
    pairs = range(2*d)
    rc = [[row[j % 2][j // 2] for j in pairs] for row in right]
    lc = [[row[j // d][j % d] for j in pairs] for row in left]
    rr = [[rc[p % d][a % (2*d)] * (a // (2*d) == p // d) for a in range(4*d)] for p in pairs]
    ll = [[lc[p // 2][a // (2*d)*d + a % (2*d) // 2] * (a % 2 == p % 2) for a in range(4*d)]
          for p in pairs]
    e1 = [[words[p % d][x // 2] * (x % 2 == p // d) for x in range(2*n)] for p in pairs]
    e2 = [[words[p // 2][x % n] * (x // n == p % 2) for x in range(2*n)] for p in pairs]
    body = ""
    for label, matrix in [("Rc", rc), ("Lc", lc), ("RR", rr), ("LL", ll)]:
        body += f"def {name}{label} : Code := {cert.literal(matrix, 256, 17)}\n"
    for label, matrix in [("Uc", words), ("E1", e1), ("E2", e2)]:
        body += f"def {name}{label} : Code := {cert.literal(matrix, 384, su)}\n"
    writer.write(f"{name}Tensors", ["Kitaev.Cut.Data"], body)
    use = f"{d} {nb} 256 17 384 {su} {name}Rc {name}Lc {name}Uc"
    body = f"theorem {name}_ten : tenB {use} = true := {cert.KERNEL}\n"
    writer.write(f"{name}Shift", [f"{name}Tensors"], body)
    more = f"{use} {name}RR {name}LL {name}E1 {name}E2"
    body = f"theorem {name}_rows : rowsB {more} = true := {cert.KERNEL}\n"
    for key, spec, exponent, field in [("u0", f"384 {su} {n} 0", su-1, "Uc"),
                                       ("z0", f"256 17 {2*d} {2*z}", 16, "Rc")]:
        word = f"{spec} (Int.ofNat (Nat.pow 2 {exponent})) ({name}{field} {z})"
        body += f"theorem {name}_{key} : oneB {word} = true := {cert.KERNEL}\n"
    writer.write(f"{name}Rows", [f"{name}Tensors"], body)


def node(build, name, here):
    writer = cert.Writer(build.out)
    c = cert.read(name, here)
    levels = len(c["CL"])
    d = len(c["R"])
    z = d-1
    nb = len(c["U"][0]).bit_length()-1
    width = c.get("width", 80)
    tensors(writer, name, c)

    def define(label, rows, width):
        code = cert.literal(cert.full(rows), width, width-1)
        return f"def {name}{label} : Code := {code}\n"

    body = define("S", c["S"][0], 60)
    for k in range(levels):
        for label, key in [("P", "P"), ("R", "Q")]:
            body += define(f"{label}_{k}", c[key][0][k], width)
        for key in ("CL", "X"):
            body += define(f"{key}_{k}", c[key][k], width)
    body += f"def {name} : RawH where\n  d := {d}\n  h := {nb-1}\n  z := {z}\n  b := {width-1}\n  K := {levels}\n  q := {c['q']}\n  u := {c['u']}\n"
    for label in ("Rc", "Lc", "Uc", "RR", "LL", "E1", "E2", "S"):
        body += f"  {label} := {name}{label}\n"
    for key in ("P", "R", "CL", "X"):
        values = [f"{name}{key}_{k}" for k in range(levels)]
        body += f"  {key} := fun k => {cert.tree(values, 'k')}\n"
    body += f"  c' := {c['c_hard']}\n  d0 := {c['d0']}\n"
    writer.write(f"{name}Data", ["RawH", f"{name}Tensors"], body)

    tests = cert.Tests(writer, name, c["tests"])
    ends = [("bflat", f"(2^{nb+1})", "bFlat"), ("left", f"(2^{nb})", "cLeft"), ("hard", f"(2^{nb})", "cHard")]
    files = []
    for i, (label, order, statement) in enumerate(ends):
        files.append(f"{name}Ends{i}")
        writer.write(files[-1], [f"{name}Data"], tests.one(label, 0, 384, order, statement))

    kinds = {"flat": (4*d, "tFlat {}"), "lcl": (2*d, "tCL {}"),
             "lx": (2*d, "tX {}"), "sh": (d, "tSh {}")}
    files.extend(tests.levels(kinds, levels, 12 if d <= 16 else 4))
    body = "set_option exponentiation.threshold 100000\n"
    body += tests.collected(kinds, levels)
    body += f"theorem {name}_good : {name}.Good where\n"
    body += f"  h0 := {cert.KERNEL}\n  zd := {cert.KERNEL}\n  q0 := {cert.KERNEL}\n  k0 := {cert.KERNEL}\n"
    body += f"  ten := ten_of {name}_ten\n  rows := rows_of (by decide +kernel) {name}_rows\n"
    body += f"  u0 := one_of {name}_u0\n  z0 := one_row (z := {z}) {name}_z0\n"
    for label, _, _ in ends:
        body += f"  {label} := {name}_{label}_0\n"
    for key in kinds:
        body += f"  {key} := {name}k_{key}\n"
    writer.write(f"{name}Good", [f"{name}Shift", f"{name}Rows", *files], body)
    for module in writer.names:
        build.module(module)
