"""Expand an energy certificate with the empty word in the final component."""
from extensions.depth.check import prior

cert = prior.certificates


def node(build, name, here):
    writer = cert.Writer(build.out)
    c = cert.read(name, here)
    levels = len(c["CL"])
    s = [cert.full(a) for a in c["S"]]
    lam = c["Lambda"]
    d, z = len(c["R"]), len(c["R"])-1
    cert.tensors(writer, name, c, 6, 97, 0)
    u = f"64 0 (Int.ofNat (Nat.pow 2 96)) ({name}Uc {z})"
    v = f"{2*d} {2*z} (Int.ofNat (Nat.pow 2 16)) ({name}Rc {z})"
    body = f"theorem {name}_u0 : oneB 320 97 {u} = true := {cert.KERNEL}\n"
    body += f"theorem {name}_z0 : oneB 256 17 {v} = true := {cert.KERNEL}\n"
    writer.write(f"{name}Word", [f"{name}Tensors"], body)

    def define(label, matrix, width):
        return f"def {name}{label} : Code := {cert.literal(matrix, width, width - 1)}\n"

    def linear(op):
        # Divide the commutator by two before packing. The coefficient restores it.
        return [[(j//32%2 - i//32%2)*op[i%64][j%64] if (i ^ 64)//64 == j//64 else 0
                 for j in range(128)] for i in range(128)]

    body = ""
    for z in range(3):
        body += define(f"S{z}", s[z], 72) + define(f"L{z}", lam[z], 53)
        body += define(f"F{z}", linear(lam[z]), 53)
        body += define(f"Y{z}", cert.gram(lam[z]), 105)
    for k in range(levels):
        for label, key in [("P", "P"), ("R", "Q")]:
            for z in range(3):
                body += define(f"{label}{z}_{k}", cert.full(c[key][z][k]), 88)
        for key in ("CL", "CR", "X"):
            body += define(f"{key}_{k}", cert.full(c[key][k]), 88)
    body += f"def {name} : RawSweep where\n  d := {d}\n  z := {d-1}\n  b := 87\n  K := {levels}\n  q := {c['q']}\n  u := {c['u']}\n"
    for label in ("Rc", "Lc", "Uc", "RR", "LL", "E1", "E2"):
        body += f"  {label} := {name}{label}\n"
    for label, key in [("S", "S"), ("Λ", "L"), ("F", "F"), ("Y", "Y")]:
        body += f"  {label} := fun q => {cert.tree([f'{name}{key}{z}' for z in range(3)], 'q')}\n"
    for key in "PR":
        rows = [cert.tree([f"{name}{key}{z}_{k}" for k in range(levels)], "k") for z in range(3)]
        body += f"  {key} := fun q k => {cert.tree(rows, 'q')}\n"
    for key in ("CL", "CR", "X"):
        body += f"  {key} := fun k => {cert.tree([f'{name}{key}_{k}' for k in range(levels)], 'k')}\n"
    body += f"  E := {c['E']}\n  c := {c['c']}\n  c' := {c['c_hard']}\n  d0 := {c['d0']}\n"
    body += "  dr := fun s => cond (Nat.beq s 0) ({}) ({})\n".format(*c["d"])
    writer.write(f"{name}Data", ["SweepRaw", f"{name}Tensors"], body)

    tests = cert.Tests(writer, name, c["tests"])
    kinds = {"flat": (4*d, "tFlat {}")}
    for a in (0, 1):
        for b in (0, 1):
            kinds[f"seg{a}{b}"] = (4*d, f"tSeg {a} {b} {{}}")
    kinds |= {"lcl": (2*d, "tCL {}"), "lcr": (2*d, "tCR {}"), "lx": (2*d, "tX {}")}
    kinds |= {"sh": (d, "tSh {}")}
    files = tests.levels(kinds, levels, 4)
    ends = [("bflat", "bFlat"), ("bseg00", "bSeg 0 0"), ("bseg01", "bSeg 0 1")]
    ends += [("bseg10", "bSeg 1 0"), ("bseg11", "bSeg 1 1")]
    ends = [(label, "(2^7)", statement) for label, statement in ends]
    ends += [("left", "(2^6)", "cLeft"), ("right", "(2^6)", "cRight"), ("hard", "(2^6)", "cHard")]
    for i, part in enumerate([ends[:2], ends[2:4], ends[4:]]):
        body = "".join(tests.one(label, 0, 320, order, text) for label, order, text in part)
        files.append(f"{name}Ends{i}")
        writer.write(files[-1], [f"{name}Data"], body)

    for q in range(3):
        y, a, f = (f"({name}.{key} {q})" for key in ("Y", "Λ", "F"))
        body = f"theorem {name}_sy{q} : ∀ i < 2^6, ∀ j < 2^6, iM 53 52 {a} i j = -iM 53 52 {a} j i := {cert.KERNEL}\n"
        body += f"theorem {name}_yy{q} : squB 105 104 53 52 64 {y} {a} = true := {cert.KERNEL}\n"
        body += f"theorem {name}_ff{q} : ∀ i < 2^7, ∀ j < 2^7, 2 * iM 53 52 {f} i j = comm 5 53 52 {a} i j := {cert.KERNEL}\n"
        files.append(f"{name}Skew{q}")
        writer.write(files[-1], [f"{name}Data"], body)

    body = "set_option exponentiation.threshold 32768\n" + tests.collected(kinds, levels)
    body += f"theorem {name}_good : {name}.Good where\n"
    body += f"  zd := {cert.KERNEL}\n  q0 := {cert.KERNEL}\n  K5 := {cert.KERNEL}\n"
    body += f"  ten := ten_of {name}_ten\n  rows := rows_of (by decide +kernel) {name}_rows\n"
    body += f"  sy := {cert.cases([f'{name}_sy{q}' for q in range(3)], 'q')}\n"
    body += f"  ff := {cert.cases([f'{name}_ff{q}' for q in range(3)], 'q')}\n"
    body += f"  yy := {cert.cases([f'squ_of {name}_yy{q}' for q in range(3)], 'q')}\n"
    body += f"  u0 := one_of {name}_u0\n  z0 := one_row (z := {d-1}) {name}_z0\n"
    body += f"  bflat := {name}_bflat_0\n  bseg := {cert.corners(name + '_bseg{}{}_0')}\n"
    body += f"  flat := {name}k_flat\n  seg := {cert.corners(name + 'k_seg{}{}')}\n"
    for label in ("left", "right", "hard"):
        body += f"  {label} := {name}_{label}_0\n"
    for label in ("lcl", "lcr", "lx", "sh"):
        body += f"  {label} := {name}k_{label}\n"
    writer.write(f"{name}Good", [f"{name}Word", f"{name}Shift", f"{name}Rows", *files], body)
    for module in writer.names:
        build.module(module)
