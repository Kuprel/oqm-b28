import BalanceProfile
import CreditRows
import LiftRange

/-! Interpolation in the coupling is checked at nine count values per row.
An affine interpolation in the right count then suffices throughout each cell. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Theory.KitaevCut.Count.Balance
open Pack
open CreditSpec (entry)
open Lift (quadOK)
noncomputable section

/-- The old normalization and edge checks use just the weights and the common energy cost. -/
def weights (U T R : Code) : CreditSpec :=
  ⟨U, T, R, 0, 0, 0, 0, 0, 0, 0, 0, 0, CQ⟩

def valid (U T R : Code) := (weights U T R).rowOK U (fun _ => 0) (fun _ => 0)

/-- The exact endpoint bound when the two counts are i and k. -/
def endpoint (p : Profile) (U T : Code) (i k : ℕ) : ℚ :=
  i * entry U i ^ 2 * (p.E*(1-k/800) - p.w - p.d*(800-((i:ℚ)+1)/2)) -
  (800*p.ν₁ + i*p.δ₁ + p.c₁) * entry U i ^ 2 -
  (800*p.ν + i*p.δ + p.c) * entry T i ^ 2

def bend (U T : Code) (i : ℕ) : ℚ :=
  i * entry U i ^ 2 * (mulC + mulW*(800-((i:ℚ)+1)/2)) +
  mulN * (819 * entry U i ^ 2 + 818 * entry T i ^ 2)

def knotOK (U T : Code) (A : ℕ → Code) (i j : ℕ) : Bool :=
  let r := (A j i : ℚ)/2^40 - 1
  decide (sliceOK (endpoint P U T i (100*j) - r) (endpoint Q₀ U T i (100*j) - r) (bend U T i))

def value (U T : Code) (t : ℝ) (i : ℕ) (k : ℝ) : ℝ :=
  i*(entry U i:ℝ)^2*(energyAt t*(1-k/800) - costAt t - shiftAt t*(800-((i:ℝ)+1)/2)) -
  (800*((nuq₁ t) + dnu₁ t*((i:ℝ)/800)) + cQ₁ t) * (entry U i:ℝ)^2 -
  (800*((nuq t) + dnu t*((i:ℝ)/800)) + cQ t) * (entry T i:ℝ)^2

variable {U T VC : Code} {A : ℕ → Code} {t : ℝ} {i j q : ℕ}

theorem knot_lower (h : knotOK U T A i j = true) (_t0 : 0 ≤ t) (t1 : t ≤ 1) (start : (1:ℝ)-fraction ≤ t) :
    (A j i:ℝ)/2^40 - 1 ≤ value U T t i (100*j) := by
  simp only [knotOK, decide_eq_true_eq] at h
  have r := h.real start t1
  simp only [endpoint, bend] at r
  push_cast at r
  simp only [value, energyAt, costAt, shiftAt, nuq₁, dnu₁, cQ₁, nuq, dnu, cQ, blend]
  push_cast
  linarith only [r]

/-- At full resolution only the final cell contains two integer counts. -/
def rightEnd (q : ℕ) : ℕ := q+q/799

theorem cell_eq (k : ℕ) : cell 800 ((k:ℝ)/800) = min k 799 := by
  rw [cell, show (↑(800:ℕ) : ℝ) * (k/800) = k by push_cast; ring, Nat.floor_natCast]

def cellOK (VC : Code) (A : ℕ → Code) (i q : ℕ) : Bool :=
  let k := rightEnd q
  let j := min (k/100) 7
  let b := Nat.sub k (Nat.mul j 100)
  Nat.ble (Nat.mul (Nat.add (dig (VC q) (min i 799)) 65536) 838860800)
    (Nat.add (Nat.mul (Nat.sub 100 b) (A j i)) (Nat.mul b (A (Nat.succ j) i)))

theorem cell_lower (knots : ∀ j < 9, knotOK U T A i j = true)
    (h : cellOK VC A i q = true) (hq : q < 800) (t0 : 0 ≤ t) (t1 : t ≤ 1) (start : (1:ℝ)-fraction ≤ t) :
    val (dig (VC q) (min i 799)) ≤ value U T t i (rightEnd q) := by
  let k := rightEnd q
  let j := min (k/100) 7
  let b := k - j*100
  have hk : k ≤ 800 := by unfold k rightEnd; omega
  have hj : j ≤ 7 := min_le_right _ _
  have hb : b ≤ 100 := by unfold b j; omega
  have ke : k = j*100 + b := by unfold b j; omega
  have r : (dig (VC q) (min i 799)+65536)*838860800 ≤
      (100-b)*A j i + b*A (j+1) i := Nat.le_of_ble_eq_true h
  have s : ((dig (VC q) (min i 799):ℝ)+65536)*838860800 ≤
      (((100-b : ℕ):ℝ))*(A j i:ℝ) + b*(A (j+1) i:ℝ) := by exact_mod_cast r
  rw [Nat.cast_sub hb] at s
  push_cast at s
  have l := mul_le_mul_of_nonneg_left (knot_lower (knots j (by omega)) t0 t1 start)
    (show 0 ≤ 100-(b:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hb))
  have u := mul_le_mul_of_nonneg_left (knot_lower (knots (j+1) (by omega)) t0 t1 start) (Nat.cast_nonneg (α := ℝ) b)
  change _ ≤ value U T t i (k:ℝ)
  rw [ke, val]
  simp only [value] at l u ⊢
  push_cast
  push_cast at u
  linarith only [s,l,u]

theorem bound (knots : ∀ i < 801, ∀ j < 9, knotOK U T A i j = true)
    (cells : ∀ i < 801, ∀ q < 800, cellOK VC A i q = true)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (start : (1:ℝ)-fraction ≤ t) (hi : i < 801)
    {y : ℝ} (hy : ∃ k : ℕ, k ≤ 800 ∧ y = (k:ℝ)/800) :
    val (dig (VC (cell 800 y)) (cell 800 (i/800))) ≤
    i*(entry U i:ℝ)^2*(energyAt t*(1-y) - costAt t - shiftAt t*(800-((i:ℝ)+1)/2)) -
    (800*(nuq₁ t + dnu₁ t*((i:ℝ)/800)) + cQ₁ t) * (entry U i:ℝ)^2 -
    (800*(nuq t + dnu t*((i:ℝ)/800)) + cQ t) * (entry T i:ℝ)^2 := by
  obtain ⟨k,hk,rfl⟩ := hy
  let q := cell 800 ((k:ℝ)/800)
  have hq : q < 800 := cell_lt (by decide) _
  have he : (k:ℝ) ≤ rightEnd q := by
    exact_mod_cast (show k ≤ rightEnd q by unfold rightEnd q; rw [cell_eq]; omega)
  have en := (show (0:ℝ) ≤ P.E by exact_mod_cast (show 0 ≤ P.E by decide +kernel)).trans (energyFloor t0)
  have le := mul_le_mul_of_nonneg_left he (show 0 ≤ (i:ℝ)*(entry U i:ℝ)^2*energyAt t by positivity)
  rw [cell_eq i]
  refine (cell_lower (knots i hi) (cells i hi q hq) hq t0 t1 start).trans ?_
  unfold value
  linarith only [le]

end
end Theory.KitaevCut.Count.Balance
