import CreditSplit
import RightGrid

/-! Rational tests for the unit vectors and their distances. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count
open Pack
noncomputable section

structure CreditSpec where
  (G T R : Code)
  (E w d ν δ c ν₁ δ₁ c₁ C : ℚ)

namespace CreditSpec
variable (S : CreditSpec)

def entry (a : Code) (i : ℕ) : ℚ := (a i : ℚ)/2^40
def wt (U : Code) (i : ℕ) : ℚ := i * entry U i ^ 2
def loss (i : ℕ) : ℚ :=
  (800*S.ν₁ + i*S.δ₁ + S.c₁) * entry S.G i ^ 2 +
  (800*S.ν + i*S.δ + S.c) * entry S.T i ^ 2

def cross (i j : ℕ) : ℚ :=
  entry S.G i * entry S.G j + entry S.T i * entry S.T j

def near (U : Code) (i j : ℕ) : Bool :=
  let p := S.cross i j
  let a := entry U i * entry U j
  decide (a ≤ p) && (decide (i = j) ||
    decide (2 ≤ 2*(entry S.R i * entry S.R j + S.C*p + i*a) + ((j:ℚ)-i)*p))

def rowOK (U A B : Code) (i : ℕ) : Bool :=
  decide (entry S.G i ≤ entry U i) &&
  (decide (entry S.R i ^ 2 + S.C * (entry S.G i ^ 2 + entry S.T i ^ 2) + wt U i ≤ 1) &&
  (every (fun h => S.near U i (i+h)) (min 14 (801-i)) &&
  (decide ((A i:ℚ)/2^40 - 1 ≤ wt U i * (S.E*(801/800)*(199/200) - S.w -
      S.d*(800-((i:ℚ)+1)/2)) - S.loss i) &&
   decide (wt U i * (S.E*(801/800)/200) ≤ (B i:ℚ)/2^40))))

def rem (U : Code) (i : ℕ) : ℝ :=
  √(1 - S.C * ((entry S.G i:ℝ)^2 + (entry S.T i:ℝ)^2) - i * (entry U i:ℝ)^2)

theorem nn (a : Code) (i : ℕ) : 0 ≤ (entry a i:ℝ) := by
  unfold entry
  push_cast
  positivity

variable {S} {U A B VC : Code} (rows : ∀ i < 801, S.rowOK U A B i = true)

include rows in
theorem residual {i : ℕ} (hi : i ≤ 800) :
    (entry S.R i:ℝ)^2 ≤ 1 - S.C * ((entry S.G i:ℝ)^2 + (entry S.T i:ℝ)^2) - i * (entry U i:ℝ)^2 := by
  have h := rows i (by omega)
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have q := (Rat.cast_le (K := ℝ)).mpr h.2.1
  unfold wt at q
  push_cast at q
  linarith only [q]

def weights (ok : ∀ i < 801, S.rowOK U A B i = true) : CreditWeights 800 13 S.C where
  u i := entry U i
  g i := entry S.G i
  t i := entry S.T i
  r := S.rem U
  nonneg i _ := nn _ _
  g0 i _ := nn _ _
  t0 i _ := nn _ _
  small i hi := by
    have h := ok i (by omega)
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Rat.cast_le (K := ℝ)).mpr h.1
  major i j le hj diff := by
    have h := ok i (by omega)
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have t := every_eq.mp h.2.2.1 (j-i) (by omega)
    rw [show i+(j-i) = j by omega] at t
    simp only [near, cross, Bool.and_eq_true] at t
    exact_mod_cast (of_decide_eq_true t.1)
  unit i hi := by
    have a := (sq_nonneg _).trans (residual ok hi)
    rw [rem, Real.sq_sqrt a]
    ring
  edge i j lt hj diff := by
    have h := ok i (by omega)
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have t := every_eq.mp h.2.2.1 (j-i) (by omega)
    rw [show i+(j-i) = j by omega] at t
    simp only [near, cross, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
    have z := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true (t.2.resolve_left lt.ne))
    push_cast at z
    have le (k : ℕ) (hk : k ≤ 800) : (entry S.R k:ℝ) ≤ S.rem U k :=
      Real.le_sqrt_of_sq_le (residual ok hk)
    have il : i ≤ 800 := by omega
    have m := mul_le_mul (le i il) (le j hj) (nn _ _) ((nn _ _).trans (le i il))
    linarith only [z,m]

include rows in
theorem bound (cells : ∀ i < 801, ∀ q < 200, DepthSpec.cellOK VC A B i q = true)
    (en : 0 ≤ (S.E:ℝ)) {i : ℕ} (hi : i < 801)
    {y : ℝ} (hy : ∃ k : ℕ, k ≤ 800 ∧ y = (k:ℝ)/800) :
    val (dig (VC (cell 200 y)) (cell 200 (i/800))) ≤
    i*(entry U i:ℝ)^2*((S.E:ℝ)*(1-y) - S.w - S.d*(800-((i:ℝ)+1)/2)) -
    (800*((S.ν₁:ℝ) + S.δ₁*((i:ℝ)/800)) + S.c₁) * (entry S.G i:ℝ)^2 -
    (800*((S.ν:ℝ) + S.δ*((i:ℝ)/800)) + S.c) * (entry S.T i:ℝ)^2 := by
  obtain ⟨k,hk,rfl⟩ := hy
  have h := rows i hi
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.1
  have b := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.2
  unfold wt loss at a
  unfold wt at b
  push_cast at a b
  set q := cell 200 ((k:ℝ)/800)
  have c := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) q)
  have m : (k:ℝ) ≤ 800 := by exact_mod_cast hk
  have grid := le_cell (N := 200) (by norm_num) (y := towardOne (k/800)) (by unfold towardOne; linarith)
  rw [same_cell k hk] at grid
  unfold towardOne at grid
  push_cast at grid
  have gain := mul_le_mul_of_nonneg_left grid
    (show 0 ≤ (i:ℝ)*(entry U i:ℝ)^2*S.E by positivity)
  rw [cell_count]
  refine (DepthSpec.cell_le_value (cells i hi q (cell_lt (by norm_num) _))).trans ?_
  linarith only [a,c,gain]

end CreditSpec
end
end Theory.KitaevCut.Count
