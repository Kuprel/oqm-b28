"""Assemble the twenty kernel-checked table steps and the long-chain estimate."""
import re
import packed
from packed import NAME, SPACE, LEVELS, PARTS, sides, tables, cert


def join(data):
    nums = "N0, N1, Nγ, gnuq, gdnu, ginnerCost, gcQ, gc12, gCQ"
    kind = tables.Kind(data, NAME, SPACE+".Tables", "Pack", "BalanceRows", "BalanceFinal", nums, "")
    from unittest.mock import patch
    from settings import FACTORS
    with patch.object(tables, "PARTS", PARTS):
        source = sides.joined(kind).replace("Zone.reserve, ", "")
    proof = re.sub(r"Zone\.(q|extra|sideL|sideR)\b", r"Zone.Mesh.\1", source)
    proof = re.sub(r"^  cap := .*\n", "", proof, flags=re.M)
    costs = "Zone.Mesh.extra, Zone.Mesh.q, Zone.rate, Zone.loss, " + nums
    proof = proof.replace("  payR :=", "  factor := by simp only [" + costs + "] <;> norm_num\n  payR :=")
    for j, values in enumerate(data["levels"]):
        terms = " ".join(map(str, values))
        proof = proof.replace(terms + " where\n",
                f"{terms} ({FACTORS[j]}) ({FACTORS[j+1]}) where\n  hT := by norm_num\n", 1)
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
theorem lower {{t : ℝ}} (t0 : 0 ≤ t) (t1 : t ≤ 1) (start : (1:ℝ)-fraction ≤ t)
    (he : 0 < coupling t) (h1 : coupling t ≤ 101/1000)
    (HW : HeldW (coupling t) (energyAt t) first (costAt t) (shiftAt t))
    (HN : HeldN (coupling t) he t) (n : ℕ) (v : Cube n → ℝ) :
    1/12000 * (v ⬝ᵥ v) ≤ KitaevCut.q (D (coupling t) n) v := by
  refine chain_lower he h1 HW HN (V0 := VC0) (V8 := VC20) (m := {data["closed"]})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by norm_num) (ev2 closed_ok) n v
  · simp only [div_one]
    exact pairs HW HN t0 t1 start hs hs' hB hM
      (U := rowL) (T := rowT) (R := rowR) (A := prices) (v1 := {v1}) (v3 := {v3})
      (by norm_num [initial, fraction, P, Q₀]) (by norm_num [initial, fraction, P, Q₀, first])
      {counts("row","valid rowL rowT rowR i = true")}
      {counts("cost","∀ j < 9, knotOK rowL rowT prices i j = true")}
      {counts("base","∀ q < 800, cellOK VC0 prices i q = true")}
      (Nat.le_of_ble_eq_true first_ok) (Nat.le_of_ble_eq_true last_ok)
      (fun q hq => Nat.le_of_ble_eq_true (every_eq.1 edge_ok q hq)) k
  · exact {up}
"""


def tables_proof(build, data, checked):
    writer = cert.Writer(build.out)
    writer.write(NAME + "Tables", [NAME + "Chunks", "DepthSettings", *checked],
                 join(data)+finish(data), SPACE+".Tables", "Pack")
    build.module(NAME + "Tables")
