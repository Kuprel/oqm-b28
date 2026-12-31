import HitTail

/-!
# First returns without an intermediate singleton
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

noncomputable def first (α b : ℝ) (n : ℕ) : ℕ → Vec n
  | 0 => 0
  | k+1 => b • step α (singles n + mask (first α b n k))

def f (α b : ℝ) (n k : ℕ) := first α b n k (point 0)

theorem first_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n k : ℕ) :
    0 ≤ first α b n k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [first]
    exact smul_nonneg hb (step_pos ha (add_nonneg (singles_nonneg _) (mask_nn ih)))

theorem first_mono (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n : ℕ) :
    Monotone (first α b n) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact first_nn ha hb n 1
  | succ k ih =>
    rw [first,first.eq_2 α b n (k+1)]
    exact smul_le_smul_of_nonneg_left (step_order ha (add_le_add_right (mask_order ih) _)) hb

theorem first_inv (α b : ℝ) (n k : ℕ) : Invariant (first α b n k) := by
  induction k with
  | zero => intro a x;rw [first];rfl
  | succ k ih =>
    have h : Invariant (singles n + mask (first α b n k)) := by
      intro a x
      simp only [Pi.add_apply,invariant_singles n a x,mask,ih a x]
    intro a x
    rw [first,Pi.smul_apply,h.step α a x]
    rfl

theorem first_point (α b : ℝ) (i : Fin (n+3)) (k : ℕ) :
    first α b n k (point i) = f α b n k := (first_inv α b n k).common i

theorem first_scale (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (hc : b ≤ c) (n k : ℕ) :
    first α b n k ≤ first α c n k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [first,first]
    apply le_trans (smul_le_smul_of_nonneg_right hc
      (step_pos ha (add_nonneg (singles_nonneg _) (mask_nn (first_nn ha hb n k)))))
    exact smul_le_smul_of_nonneg_left (step_order ha (add_le_add_right (mask_order ih) _)) (hb.trans hc)

theorem f_scale (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (hc : b ≤ c) (n k : ℕ) :
    c * f α b n k ≤ b * f α c n k := by
  cases k with
  | zero => simp [f,first]
  | succ k =>
    rw [f,f,first,first,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm c]
    have h := step_order ha (add_le_add_right (mask_order (first_scale ha hb hc n k)) (singles n))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _) (hb.trans hc)) hb

end
end Theory.KitaevPauli.Ring.Hit
