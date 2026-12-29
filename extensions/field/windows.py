"""Generate the Lean certificate for a pair of end operators and the run estimate."""
from pathlib import Path
from extensions.peak.check import depth

cert = depth.prior.certificates
HERE = Path(__file__).resolve().parent
KERNEL = cert.KERNEL


def endpoints(c):
    """Expand the two five-bit operators, their linear terms and their Gram matrices."""
    left, right = c["La"], c["Lb"]
    sign = lambda i: 1 - 2 * (i & 1)
    words = range(64)
    ua = [[left[i//2][j//2] if i%2 == j%2 else 0 for j in words] for i in words]
    ub = [[right[i%32][j%32] if i//32 == j//32 else 0 for j in words] for i in words]
    fa = [[sign(i)*ua[i][j] + sign(j)*ua[j][i] for j in words] for i in words]
    fb = [[(sign(i//16)-sign(j//16))*ub[i ^ 32][j] for j in words] for i in words]
    return [("Ua", ua, 52), ("Ub", ub, 52), ("Fa", fa, 53), ("Fb", fb, 53)], [
        ("La", left, 52), ("Lb", right, 52),
        ("Ya", cert.gram(ua), 104), ("Yb", cert.gram(ub), 104)]


def node(build, name, folder=HERE):
    writer = cert.Writer(build.out)
    c = cert.read(name, folder)
    levels = len(c["P"])
    cert.tensors(writer, name, c, 5, 81, 2)
    layout, ends = endpoints(c)
    single = [(k, cert.full(c[k]), w) for k, w in [("S", 72), ("SL", 52), ("SR", 52), ("N", 14)]]
    single += ends
    body = ""
    for label, matrix, width in single + layout:
        body += f"def {name}{label} : Code := {cert.literal(matrix, width, width-1)}\n"
    body += f"def {name}Ends : Layout := ⟨{', '.join(name+t[0] for t in layout)}⟩\n"
    family = [("P", "P"), ("R", "Q"), ("CL", "CL"), ("CR", "CR")]
    for k in range(levels):
        for label, key in family:
            v = cert.literal(cert.full(c[key][k]), 92, 91)
            body += f"def {name}{label}_{k} : Code := {v}\n"
    body += f"def {name} : RawN where\n  K := {levels}\n  D := {c['D']}\n  u := {c['u']}\n"
    for label in ("Rc", "Lc", "Uc", "RR", "LL", "E1", "E2", *(t[0] for t in single)):
        body += f"  {label} := {name}{label}\n"
    for label, _ in family:
        names = [f"{name}{label}_{k}" for k in range(levels)]
        body += f"  {label} := fun k => {cert.tree(names, 'k')}\n"
    for label, key in [("C", "C"), ("νq", "nu"), ("dν", "dnu"), ("c1", "c1"), ("c2", "c2")]:
        body += f"  {label} := {c[key]}\n"
    writer.write(f"{name}Data", [f"{name}Tensors", "FieldRaw"], body)

    tests = cert.Tests(writer, name, c["tests"])
    kinds = {"lev": (84, "lev {}"), "lcl": (42, "tCL {}"), "lcr": (42, "tCR {}")}
    files = tests.levels(kinds, levels, 6)
    for i in ("a", "b"):
        files.append(f"{name}Gram{i}")
        claim = f"squB 104 103 52 51 64 {name}.Y{i} {name}Ends.U{i} = true"
        writer.write(files[-1], [f"{name}Data"], f"theorem {name}_y{i} : {claim} := {KERNEL}\n")
    files.append(f"{name}Fits")
    body = f"theorem {name}_fit : {name}Ends.Fits {name} where\n"
    for label in ("sa", "sb", "ua", "ub", "fa", "fb"):
        body += f"  {label} := {KERNEL}\n"
    body += f"  ya := squ_of {name}_ya\n  yb := squ_of {name}_yb\n"
    writer.write(files[-1], files[-3:-1], body)
    files += [f"{name}Ends0", f"{name}Ends1"]
    writer.write(files[-2], [f"{name}Data"], tests.one("sr", 0, 192, "(2^8)", f"fieldR {name}Ends"))
    body = tests.one("bot", 0, 320, "(2^6)", "bot") + tests.one("left", 0, 320, "(2^5)", "left")
    body += tests.one("right", 0, 320, "(2^5)", "right") + tests.one("sl", 0, 192, "(2^6)", f"fieldL {name}Ends")
    body += f"theorem {name}_pn : pnB 84 42 12 14 13 {name}.N = true := {KERNEL}\n"
    sizes = "21 12 5 256 17 320 81 16 8 12 14 13"
    use = " ".join(f"{name}.{label}" for label in ("gn", "gd", "Rc", "Uc", "N"))
    claim = f"cover {sizes} {use} RawN.ij (v+2^14*q) j = true"
    body += f"theorem {name}_cv : ∀ v < 4, ∀ q < 2, ∀ j < 13, {claim} := {KERNEL}\n"
    body += f"theorem {name}_includes : {name}.Includes := by unfold RawN.Includes; decide +kernel\n"
    writer.write(files[-1], [f"{name}Data"], body)

    body = "set_option exponentiation.threshold 32768\n" + tests.collected(kinds, levels)
    body += f"theorem {name}_good : {name}.FieldGood {name}Ends where\n"
    body += f"  D0 := {KERNEL}\n  K9 := {KERNEL}\n  C0 := {KERNEL}\n"
    body += f"  ten := ten_of {name}_ten\n  rows := rows_of (by norm_num) {name}_rows\n"
    body += f"  u0 := one_of {name}_u0\n  u1 := one_of {name}_u1\n"
    body += f"  z0 := one_row (z := 12) {name}_z0\n  z1 := one_row (z := 13) {name}_z1\n"
    body += f"  fp := fp_of {name}_fp\n  pN := pn_of {name}_pn\n  cN := {name}_cv\n"
    body += f"  ends := {name}_fit\n"
    for label in ("bot", "left", "right", "sl", "sr"):
        body += f"  {label} := {name}_{label}_0\n"
    for label in kinds:
        body += f"  {label} := {name}k_{label}\n"
    writer.write(f"{name}Good", [f"{name}Shift", f"{name}Rows", *files], body)
    for module in writer.names:
        build.module(module)
