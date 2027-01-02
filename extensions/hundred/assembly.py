"""Assemble the twenty kernel-checked table steps and the long-chain estimate."""
import re
import packed
from packed import NAME, SPACE, LEVELS, PARTS, sides, tables, cert


def join(data):
    nums = "N0, N1, Nγ, gnuq, gdnu, ginnerCost, gcQ, gc12, gCQ"
    kind = tables.Kind(data, NAME, SPACE+".Tables", "Pack", "HundredRows", "HundredFinal", nums, "")
    assert tables.PARTS == PARTS
    proof = re.sub(r"Zone\.(q|extra|reserve|sideL|sideR)\b", r"Zone.Fine.\1", sides.joined(kind))
    return proof


def counts(name, prop):
    clause = ("(every_eq.1 "+name+"{})" if name == "row" else
              "(fun p hp => every_eq.1 (every_eq.1 "+name+"{} p hp))")
    return ("(Depth.Tables.all_counts (P := fun i => "+prop+")\n        "+
            " ".join(clause.format(i) for i in range(16))+")")


def finish(data):
    v1, v3 = data["v"]
    up = "h"
    for j in range(LEVELS):
        up = f"(level_step HN hs hM level{j} {up})"
    return f"""
theorem lower {{t : ℝ}} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (he : 0 < coupling t) (h1 : coupling t ≤ 1/10)
    (HW : HeldW (coupling t) (energyAt t) first (costAt t) (shiftAt t))
    (HN : HeldN (coupling t) he t) (n : ℕ) (v : Cube n → ℝ) :
    1/4200 * (v ⬝ᵥ v) ≤ KitaevCut.q (D (coupling t) n) v := by
  refine chain_lower he h1 HW HN (V0 := VC0) (V8 := VC20) (m := {data["closed"]})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by norm_num) (ev2 closed_ok) n v
  · exact pairs HW HN t0 t1 hs hs' hB hM
      (U := rowL) (T := rowT) (R := rowR) (A := prices) (v1 := {v1}) (v3 := {v3})
      (by norm_num [P]) (by norm_num [P, first])
      {counts("row","valid rowL rowT rowR i = true")}
      {counts("cost","∀ j < 9, knotOK rowL rowT prices i j = true")}
      {counts("base","∀ q < 400, cellOK VC0 prices i q = true")}
      (Nat.le_of_ble_eq_true first_ok) (Nat.le_of_ble_eq_true last_ok)
      (fun q hq => Nat.le_of_ble_eq_true (every_eq.1 edge_ok q hq)) k
  · exact {up}
"""


def tables_proof(build, data, checked):
    writer = cert.Writer(build.out)
    writer.write(NAME + "Tables", [NAME + "Chunks", "DepthSettings", *checked],
                 join(data)+finish(data), SPACE+".Tables", "Pack")
    build.module(NAME + "Tables")
