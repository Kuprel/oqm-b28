import RenewalVector

/-!
# Linear combinations of solutions at one radius

A single layer is finite and belongs to every weighted space. At the
large radius solve for each such datum. For any finite combination,
additivity and real homogeneity identify the resulting linear equation.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset
noncomputable section

variable {r M e : ℝ} {h u v V : Series}

theorem Weighted.bounded (hw : Weighted r u) : ∃ K, AtMost r K u := by
  let m := ∑' n, (r^n * size n u)^2
  refine ⟨Real.sqrt m, Real.sqrt_nonneg _, fun s => ?_⟩
  have hm : 0 ≤ m := tsum_nonneg (fun n => sq_nonneg _)
  rw [Real.sq_sqrt hm]
  exact hw.sum_le_tsum s (fun _ _ => sq_nonneg _)

theorem Weighted.add (hw : Weighted r u) (hv : Weighted r v) (hr : 0 ≤ r) :
    Weighted r (u+v) := by
  obtain ⟨_,hu⟩ := hw.bounded
  obtain ⟨_,hv⟩ := hv.bounded
  exact (hu.add hv hr).weighted

theorem Weighted.smul (hw : Weighted r u) (c : ℝ) : Weighted r (c • u) := by
  apply (hw.mul_left (|c|^2)).congr
  intro n
  rw [size_smul]
  ring

theorem Weighted.restrict (hw : Weighted r u) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ r) :
    Weighted s u := by
  obtain ⟨_, hu⟩ := hw.bounded
  exact (hu.restrict hs h).weighted

theorem Step.smul (hu : Step u) (c : ℝ) : Step (c • u) := by
  exact ⟨by rw [grade_smul, hu.even], by simp [hu.empty]⟩

theorem left_smul (c : ℝ) (u : Series) : leftRun (c • u) = c • leftRun u := by
  funext w
  simp [leftRun, run, front, tsum_mul_left]

theorem right_smul (e c : ℝ) (u : Series) : rightRun e (c • u) = c • rightRun e u := by
  have h : endOne (c • u) = c • endOne u := by funext w; simp [endOne]
  have hb : run back (c • u) = c • run back u := by
    funext w
    simp [run, back, tsum_mul_left]
  simp only [rightRun, proj, h, hb, Pi.smul_apply, smul_eq_mul]
  module

theorem derivG_smul (e c : ℝ) (V u : Series) : derivG e V (c • u) = c • derivG e V u := by
  have hs (g : Series) : stripRight (c • g) = c • stripRight g := rfl
  simp only [derivG, base, bil, plus, left_smul, right_smul, tailAt_smul, hs, charge_smul,
    toggle_smul, smul_mul, mul_smul]
  module

namespace Newton

def single (k : ℕ) (h : Series) : Series := fun w => if w.length = k then h w else 0

theorem single_odd (ho : grade h = -h) (k : ℕ) : grade (single k h) = -single k h := by
  funext w
  simp [grade, single]
  split <;> simp_all only [show sign w * h w = -h w from congrFun ho w, neg_zero]

theorem size_single (k n : ℕ) (h : Series) :
    size n (single k h) = if n = k then size n h else 0 := by
  by_cases hn : n = k
  · simp [size, mass, layer, single, hn]
  · simp [size, mass, layer, single, hn]

theorem single_weighted (r : ℝ) (k : ℕ) (h : Series) : Weighted r (single k h) := by
  apply summable_of_ne_finset_zero (s := {k})
  intro n hn
  simp only [mem_singleton] at hn
  simp [size_single, hn]

theorem combo_single_apply (S : Finset ℕ) (h : Series) (c : ℕ → ℝ) (w : Word) :
    combination S (fun k => single k h) c w =
      if w.length ∈ S then c w.length * h w else 0 := by
  simp [combination, single]

theorem combo_size (S : Finset ℕ) (h : Series) (c : ℕ → ℝ) (n : ℕ) :
    size n (combination S (fun k => single k h) c) =
      if n ∈ S then |c n| * size n h else 0 := by
  by_cases hn : n ∈ S
  · simp only [hn, ↓reduceIte, ← size_smul]
    simp [size, mass, layer, combo_single_apply, hn]
  · simp [size, mass, layer, combo_single_apply, hn]

theorem combo_input (S : Finset ℕ) (h : Series) (r : ℝ) (c : ℕ → ℝ) :
    AtMost r (Real.sqrt (cost S h r c)) (combination S (fun k => single k h) c) := by
  refine ⟨Real.sqrt_nonneg _, fun T => ?_⟩
  rw [Real.sq_sqrt (cost_nonneg _ _ _ _)]
  calc
    _ = ∑ n ∈ T ∩ S, (c n*r^n*size n h)^2 := by
      rw [← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      rw [combo_size]
      split
      · rw [mul_pow, mul_pow, mul_pow, sq_abs]
        ring
      · simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)

theorem solve_combo {U : ℕ → Series} (hstep : ∀ k, Step (U k))
    (hw : ∀ k, Weighted 1.01325 (U k))
    (he : ∀ k, single k h + derivG e V (U k) = 0)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    Step (combination S U c) ∧ Weighted 1.01325 (combination S U c) ∧
    combination S (fun k => single k h) c + derivG e V (combination S U c) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [combination, sum_empty, derivG_zero, zero_add]
    exact ⟨Step.zero, (AtMost.zero _ (le_refl 0)).weighted, trivial⟩
  | @insert k S hk ih =>
    obtain ⟨hs, hb, hg⟩ := ih
    have h1 := (hw k).smul (c k)
    have h2 : (1:ℝ) < 1.01325 := by norm_num
    have ht (U : ℕ → Series) : combination (insert k S) U c = c k • U k + combination S U c :=
      sum_insert hk
    rw [ht, ht]
    refine ⟨((hstep k).smul _).add hs, h1.add hb (by norm_num), ?_⟩
    rw [derivG_add e V (h1.decay h2) (hb.decay h2), derivG_smul]
    have h3 := eq_neg_of_add_eq_zero_left (he k)
    rw [h3, eq_neg_of_add_eq_zero_left hg, smul_neg]
    abel

end Newton
end
end Theory.KitaevCut.Renewal
