"""Generate the packed column, row, angle and price tests. Lean checks every entry."""
import gzip
import json
from pathlib import Path

from extensions.localized import sides
from grid import generate
from settings import NAME, SIZE, SPACE, LEVELS

HERE = Path(__file__).resolve().parent
tables = sides.tables
cert = sides.prior.certificates
PARTS = 32
HEIGHT = SIZE // PARTS
CHECK = "by decide +kernel"


def begin(build):
    for name, src in generate():
        (build.out / f"{name}.lean").write_text(src)
        build.module(name)
    for name in ('MeshGate', 'MeshLevel'):
        build.copy(HERE / (name + '.lean'))


def entries(build, data):
    w = cert.Writer(build.out)

    def emit(name, imports, body):
        w.write(NAME + name, imports, body, SPACE + ".Tables", "Pack")
        build.module(NAME + name)

    def test(name, check, n=SIZE):
        return tables.every(name, check, n)

    base = ["Kitaev.Cut.Tab"]
    defs = ""
    for name, k, expr in (("ones", 1, "1"), ("high", 2**31, "2^31"),
                          ("mask", 2**17-1, "2^17-1"), ("cap", 78643, "78643")):
        defs += f"def {name} : ℕ := {tables.pack([k]*SIZE):#x}\n"
        defs += f"theorem {name}_eq : {name} = pk (fun _ => {expr}) {SIZE} := {CHECK}\n"
    emit("TableConstants", base, defs)
    for j in range(LEVELS+1):
        body = ""
        check = ""
        for key in (("V", "W") if j < LEVELS else ("V",)):
            matrix = data[key][j]
            for suffix, block in (("R", matrix), ("C", zip(*matrix))):
                name = f"{key}{suffix}{j}"
                body += tables.select(name, list(map(tables.pack, block)))
                check += test("small"+name, f"small mask ({name} p)")
            check += test(f"turn{key}{j}", f"every (turn {key}R{j} {key}C{j} p) {SIZE}")
        emit(f"Table{j}", base, body)
        emit(f"TableRange{j}", [NAME+"TableConstants", NAME+f"Table{j}"], check)
    for j, level in enumerate(data["levels"]):
        left, right = (v.replace("Zone.", "Zone.Mesh.") for v in sides.sides(level, j))
        imports = ["MeshGate", NAME+"TableConstants", NAME+f"Table{j}", NAME+f"Table{j+1}"]
        for k in range(PARTS):
            row = f"(Nat.add {k*HEIGHT} p)"
            body = test(f"right{j}_{k}", f"every ({right} {row}) {SIZE}", HEIGHT)
            body += test(f"left{j}_{k}", f"every ({left} {row}) {SIZE}", HEIGHT)
            emit(f"TableStep{j}_{k}", imports, body)

    assert data["L"] == data["G"]
    values = "".join(tables.select("row"+k, data[k]) for k in "LTR")
    names = []
    for k, row in enumerate(zip(*data["knots"])):
        names.append(f"price{k}")
        values += tables.select(names[-1], row)
    assert len(names) == 9
    values += f"def prices : ℕ → Code := fun j => {cert.tree(names, 'j')}\n"
    emit("TableFirst", [NAME+"Rows"], values)
    for k in range(16):
        i = f"(Nat.add {50*k} p)"
        count = 50 + (k == 15)
        body = test(f"row{k}", f"valid rowL rowT rowR {i}", count)
        body += test(f"cost{k}", f"every (knotOK rowL rowT prices {i}) 9", count)
        body += test(f"base{k}", f"every (cellOK VC0 prices {i}) {SIZE}", count)
        emit(f"TableStart{k}", [NAME+"TableFirst", NAME+"Table0"], body)
    v1, v3 = data["v"]
    tests = f"""theorem first_ok : Nat.ble (dig (VC0 0) 0) 65536 = true := {CHECK}
theorem last_ok : Nat.ble (dig (VC0 799) 799) 65536 = true := {CHECK}
theorem edge_ok : every (fun q => Nat.ble (Nat.add (Nat.mul (dig (VC0 q) 799) 8388608) (Nat.mul q {v1})) (Nat.add {v3} (Nat.mul 65536 8388608))) 800 = true := {CHECK}
theorem closed_ok : every (fun p => every (fitOK VC20 {data['closed']} p) 800) 800 = true := {CHECK}
"""
    emit("TableEnds", [NAME+"Table0", NAME+"Table20", NAME+"Final"], tests)
    return [n for n in w.names if any(k in n for k in ("TableRange", "TableStep", "TableStart", "TableEnds"))]


def read():
    with gzip.open(HERE / "balance.json.gz", "rt") as file:
        return json.load(file)
