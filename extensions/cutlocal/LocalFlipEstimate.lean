import LocalFlipTransition

/-!
# Controlling the sign of each neighboring-flip product
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.LocalFlip
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Occup
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def radius (a b c d : ℝ) := |a| * d + |b| * c + c*d

theorem product_bound {x y : ℝ} (hx : |x-a| ≤ c) (hy : |y-b| ≤ s) :
    |x*y - a*b| ≤ radius a b c s := by
  rw [show x*y-a*b = a*(y-b) + b*(x-a) + (x-a)*(y-b) by ring]
  have hc := (abs_nonneg _).trans hx
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,radius]
  gcongr

theorem diff_bound {x y : ℝ} (hx : |x-a| ≤ c) (hy : |y-b| ≤ s) :
    |(x-y) - (a-b)| ≤ c+s := by
  rw [show (x-y) - (a-b) = (x-a) - (y-b) by ring]
  exact (abs_sub _ _).trans (add_le_add hx hy)

def localError : ∀ k, (Cube (k+1) → ℝ) → (Cube (k+1) → ℝ) → Cube (k-1) → ℝ
  | 0, w, z, x =>
    radius (kept w x - added w x) (kept w x - added w x)
      (kept z x + added z x) (kept z x + added z x)
  | _+1, w, z, x =>
    2*radius (kept (kept w) x - added (added w) x) (added (kept w) x - kept (added w) x)
      (kept (kept z) x + added (added z) x) (added (kept z) x + kept (added z) x)

theorem localError_bound {v w z : Cube (k+1) → ℝ}
    (hv : ∀ i, |v i - w i| ≤ z i) (x : Cube (k-1)) :
    |localRow k v x - localRow k w x| ≤ localError k w z x := by
  cases k with
  | zero =>
    simp only [localRow,localError,pow_two]
    have e := diff_bound (hv (Sum.inl x)) (hv (Sum.inr x))
    exact product_bound e e
  | succ k =>
    simp only [localRow,localError,product,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have e := diff_bound (hv (Sum.inl (Sum.inl x))) (hv (Sum.inr (Sum.inr x)))
    have f := diff_bound (hv (Sum.inl (Sum.inr x))) (hv (Sum.inr (Sum.inl x)))
    exact mul_le_mul_of_nonneg_left (product_bound e f) (by norm_num)

noncomputable def allowance (k : ℕ) :
    ∀ j, (Cube (k+1+j) → ℝ) → (Cube (k+1+j) → ℝ) → Cube (k-1) → ℝ
  | 0, w, z => localError k w z
  | j+1, w, z => fun x => allowance k j (kept w) (kept z) x +
      allowance k j (added w) (added z) x

theorem allowance_bound {v w z : Cube (k+1+j) → ℝ}
    (hv : ∀ i, |v i - w i| ≤ z i) (x : Cube (k-1)) :
    |slice k j v x - slice k j w x| ≤ allowance k j w z x := by
  induction j with
  | zero => exact localError_bound hv x
  | succ j ih =>
    simp only [slice,allowance]
    exact diff_bound (ih (v := kept v) (w := kept w) (z := kept z) (fun i => hv (Sum.inl i)))
      (ih (v := added v) (w := added w) (z := added z) (fun i => hv (Sum.inr i)))

end
end Theory.KitaevCut.LocalFlip
