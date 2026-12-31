import HitLoop
import EndpointPair

/-!
# First returns of a prescribed length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

noncomputable def piece (α : ℝ) (n : ℕ) : ℕ → Vec n
  | 0 => step α (singles n)
  | k+1 => step α (mask (piece α n k))

def term (α : ℝ) (n k : ℕ) := piece α n k (point 0)

theorem mask_add (v w : Vec n) : mask (v+w) = mask v + mask w := by
  ext x
  simp only [mask,Pi.add_apply]
  split <;> simp

theorem mask_smul (v : Vec n) (a : ℝ) : mask (a • v) = a • mask v := by
  ext x
  simp only [mask,Pi.smul_apply]
  split <;> simp

theorem mask_idem (v : Vec n) : mask (mask v) = mask v := by
  ext x
  by_cases h : singles n x = 1 <;> simp [mask,h]

theorem Invariant.mask {v : Vec n} (h : Invariant v) : Invariant (Hit.mask v) := by
  intro a x
  simp only [Hit.mask,invariant_singles n a x,h a x]

theorem piece_inv (α : ℝ) (n k : ℕ) : Invariant (piece α n k) := by
  induction k with
  | zero => exact (invariant_singles n).step α
  | succ _ ih => exact ih.mask.step α

theorem term_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 ≤ term α n k := by
  suffices 0 ≤ piece α n k from this (point 0)
  induction k with
  | zero => exact step_pos ha (singles_nonneg n)
  | succ _ ih => exact step_pos ha (mask_nn ih)

theorem first_piece (α b : ℝ) (n k : ℕ) :
    first α b n (k+1) = first α b n k + b^(k+1) • piece α n k := by
  induction k with
  | zero =>
    have he : mask (0 : Vec n) = 0 := by ext; simp [mask]
    simp only [first,he,add_zero,zero_add,pow_one,piece]
  | succ k ih =>
    conv => lhs;rw [first,ih,mask_add,mask_smul,← add_assoc,step_add,step_smul,smul_add,smul_smul,← pow_succ']
    rfl

theorem term_inc (α b : ℝ) (n k : ℕ) :
    f α b n (k+1) = f α b n k + b^(k+1)*term α n k := by
  rw [f,first_piece]
  rfl

theorem f_zero (α b : ℝ) (n : ℕ) : f α b n 0 = 0 := rfl

theorem f_sum (α b : ℝ) (n k : ℕ) :
    f α b n k = ∑ i ∈ Finset.range k, b^(i+1)*term α n i := by
  induction k with
  | zero => simp [f_zero]
  | succ k ih => rw [term_inc,ih,Finset.sum_range_succ]

theorem f_one (α b : ℝ) (n : ℕ) : f α b n 1 = b * term α n 0 := by
  rw [term_inc,f_zero,zero_add,pow_one]

theorem first_long (α b : ℝ) (n k : ℕ) :
    f α b n (k+1) = b * term α n 0 + b^2 * ∑ j ∈ Finset.range k, b^j * term α n (j+1) := by
  induction k with
  | zero => simp [f_one]
  | succ k ih =>
    rw [term_inc,ih,Finset.sum_range_succ,pow_succ b (k+1),pow_succ b k]
    ring

theorem two_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    term α n 1 ≤ (2*α)^2/((n+3:ℕ):ℝ) := by
  have h := total_le ha n 2
  rw [term_inc,one_step ha n,one_pow] at h
  linarith only [h]

end
end Theory.KitaevPauli.Ring.Hit
