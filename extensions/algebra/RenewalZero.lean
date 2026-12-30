import Kitaev.Cut.Extremes
import RenewalStrips

/-!
# From an exact solution of the block equation to zero density

The existence of a solution of the nonlinear equation is an explicit
hypothesis. The charge cancellation, estimates at the ends, finite-volume
comparison, and passage to the limit are proved here and in the imports.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open KitaevLimit
noncomputable section

variable {W : Series} {α e r : ℝ}

@[simp] theorem mass_vanish (n : ℕ) : mass n 0 = 0 := by simp [mass, layer]

theorem size_append (n : ℕ) (b : Series) : size (n+1) (b ⋆ᵣ y) = size n b := by
  have h (j : Bool) : fromRight j (b ⋆ᵣ y) = if j = true then b else 0 := by
    funext w
    cases j <;> simp [fromRight, y, append_bit]
  rw [size, mass_last, h, h]
  simp [size]

theorem size_prepend (n : ℕ) (c : Series) : size (n+1) (y ⋆ᵣ c) = size n c := by
  rw [size, mass_succ, y_mul]
  simp [size]

theorem size_proj (n : ℕ) (f : Series) : size n (proj f) ≤ size n f := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro v _
  unfold layer
  cases word n v with
  | nil => simp [proj]
  | cons i w =>
    simp [proj, empty, endOne]
    split <;> simp [sq_nonneg]

theorem Summed.add {f g : Series} (hf : Summed f) (hg : Summed g) : Summed (f+g) := by
  exact Summable.of_nonneg_of_le (fun n => size_nonneg n (f+g))
    (fun n => size_add n f g) (Summable.add hf hg)

theorem Summed.smul {f : Series} (hf : Summed f) (a : ℝ) : Summed (a • f) := by
  simpa only [Summed, size_smul] using hf.mul_left |a|

theorem left_summed (e : ℝ) (hw : Decays W) : Summed (leftTerm e (leftRun W)) := by
  have h : Summed (leftRun W) :=
    (run_decay hw (op := front) (fun k n => size_front n W k)).summed
  apply Summed.smul
  unfold Summed
  apply (summable_nat_add_iff 1).mp
  simpa only [Summed, size_append] using h

theorem right_summed (e : ℝ) (hw : Decays W) : Summed (rightTerm (rightRun e W)) := by
  have a : Summed (proj W) :=
    Summable.of_nonneg_of_le (fun n => size_nonneg n (proj W)) (fun n => size_proj n W) hw.summed
  have b := (run_decay hw (op := back) (fun k n => size_back n W k)).summed
  have h : Summed (rightRun e W) := (a.smul 2).add (b.smul e)
  unfold Summed
  apply (summable_nat_add_iff 1).mp
  simpa only [Summed, rightTerm, size_neg, size_prepend] using h

/-- A series in a square-summable length weight with radius above one
has geometrically decaying layer norms. -/
def Weighted (r : ℝ) (W : Series) : Prop :=
  Summable fun n => (r^n * size n W)^2

theorem Weighted.decay (h : Weighted r W) (hr : 1 < r) : Decays W := by
  have h0 : 0 < r := by linarith
  let c := ∑' n, (r^n * size n W)^2
  refine ⟨r⁻¹, Real.sqrt c, (inv_pos.mpr h0).le, inv_lt_one_of_one_lt₀ hr,
    Real.sqrt_nonneg _, ?_⟩
  intro n
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h0 n), mul_comm]
  have hq : (r^n * size n W)^2 ≤ c := h.le_tsum n (fun _ _ => sq_nonneg _)
  have hn := mul_nonneg (pow_nonneg h0.le n) (size_nonneg n W)
  simpa only [Real.sqrt_sq hn] using Real.sqrt_le_sqrt hq

/-- One exact, even solution, with no condition on the number of sites. -/
def HasSolution (e : ℝ) : Prop :=
  ∃ (r : ℝ) (W : Series), 1 < r ∧ Weighted r W ∧ grade W = W ∧ W [] = e/2 ∧ G e W = 0

theorem zero_of_solution (he : 0 < e) (ha : 0 < α) (hb : α < 1/2)
    (hr : 1-α = α*(1+e)) (hs : HasSolution e) : densityE α = 0 := by
  obtain ⟨r,W,hr1,hw,hp,h0,hg⟩ := hs
  have hd := hw.decay hr1
  exact of_blocks he ha hb hr (solves_of_G e hd hp h0 hg)
    (left_summed e hd) (right_summed e hd)

theorem bulk_of_solution (he : 0 < e) (hs : HasSolution e) : bulk e = 0 := by
  have h2 : 0 < 2+e := by linarith
  refine zero_of_solution he (by positivity : 0 < 1/(2+e)) ?_ ?_ hs
  · rw [div_lt_div_iff₀ h2 (by norm_num : (0:ℝ) < 2)]
    linarith
  · field_simp
    ring

end
end Theory.KitaevCut.Renewal
