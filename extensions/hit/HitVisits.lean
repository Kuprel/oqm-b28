import HitWeight

/-!
# Weighted visits to the set of singletons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

noncomputable def visits (α b : ℝ) (n : ℕ) : ℕ → Vec n
  | 0 => 0
  | k+1 => singles n + b • step α (visits α b n k)

def series (α b : ℝ) (n k : ℕ) := visits α b n k (point 0)

theorem visits_inv (α b : ℝ) (n k : ℕ) : Invariant (visits α b n k) := by
  induction k with
  | zero => intro a x;rw [visits];rfl
  | succ k ih =>
    intro a x
    rw [visits,Pi.add_apply,Pi.smul_apply,invariant_singles n a x,ih.step α a x]
    rfl

theorem visit_point (α b : ℝ) (i : Fin (n+3)) (k : ℕ) :
    visits α b n k (point i) = series α b n k :=
  (visits_inv α b n k).common i

theorem visit_inc (α b : ℝ) (n k : ℕ) :
    visits α b n (k+1) = visits α b n k + b^k • weight α n k := by
  induction k with
  | zero => simp only [visits,step,mulVec_zero,smul_zero,add_zero,zero_add,weight_empty,pow_zero,one_smul]
  | succ k ih =>
    calc
      _ = singles n + b • step α (visits α b n (k+1)) := rfl
      _ = _ := by
        rw [ih,step_add,step_smul,smul_add,smul_smul,← pow_succ',weight_next,← add_assoc]
        rw [← visits,ih]

theorem series_zero (α b : ℝ) (n : ℕ) : series α b n 0 = 0 := rfl

theorem series_inc (α b : ℝ) (n k : ℕ) :
    series α b n (k+1) = series α b n k + b^k * pinned α n k := by
  rw [series,visit_inc]
  rfl

theorem series_sum (α b : ℝ) (n k : ℕ) :
    series α b n k = ∑ j ∈ Finset.range k, b^j * pinned α n j := by
  induction k with
  | zero => simp [series_zero]
  | succ k ih => rw [series_inc,ih,Finset.sum_range_succ]

theorem series_mono (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n : ℕ) :
    Monotone (series α b n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [series_inc]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hb _) (weight_nn ha n k _))

theorem series_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n k : ℕ) :
    0 ≤ series α b n k := by
  rw [← series_zero α b n]
  exact series_mono ha hb n (Nat.zero_le _)

theorem probability_sum (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    volume α n k + (1-2*α)^2 * series α 1 n k = 1 := by
  induction k with
  | zero => simp [volume_empty,series_zero]
  | succ k ih =>
    rw [series_inc,one_pow,one_mul]
    linarith only [ih,volume_drop ha n k]

end
end Theory.KitaevPauli.Ring.Hit
