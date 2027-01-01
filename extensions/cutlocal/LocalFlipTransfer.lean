import LocalFlipEstimate
import CutBarrierScale

/-!
# Transferring a certified local sign to the exact kernel
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.LocalFlip
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Occup
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem scaled_kept (u : Cube (n+1) → ℝ) (r : ℝ) :
    kept (r • u) = r • kept u := rfl

theorem scaled_added (u : Cube (n+1) → ℝ) (r : ℝ) :
    added (r • u) = r • added u := rfl

theorem scaled_row (u : Cube (k+1) → ℝ) (r : ℝ) (x : Cube (k-1)) :
    localRow k (r • u) x = r^2 * localRow k u x := by
  cases k <;> simp only [localRow,product,scaled_kept,scaled_added,Pi.smul_apply,smul_eq_mul] <;> ring

theorem scaled_slice (u : Cube (k+1+j) → ℝ) (r : ℝ) (x : Cube (k-1)) :
    slice k j (r • u) x = r^2 * slice k j u x := by
  induction j with
  | zero => exact scaled_row u r x
  | succ j ih => simp only [slice,scaled_kept,scaled_added,ih,mul_sub]

theorem slice_pos {u w z : Cube (k+1+j) → ℝ} (x : Cube (k-1))
    (hv : ∀ i, |(r • u - w) i| ≤ z i)
    (hc : allowance k j w z x < slice k j w x) : 0 < slice k j u x := by
  have e := (abs_le.mp (allowance_bound (v := r • u) (w := w) hv x)).1
  rw [scaled_slice] at e
  exact pos_of_mul_pos_right (show 0 < r^2 * slice k j u x by linarith) (sq_nonneg r)

theorem checked {u w y z : Cube (k+1+j) → ℝ} {L M : ℝ}
    (bar : Barrier.Check p h L M a w y z) (ht : 0 < t) (hr : (D t (k+1+j)).det = 0)
    (hu : Good (D t (k+1+j)) u 0) (x : Cube (k-1))
    (hc : allowance k j w z x < slice k j w x) : 0 < slice k j u x := by
  obtain ⟨r,_,hv⟩ := bar.uniform.test.band ht hr hu
  exact slice_pos x hv hc

end
end Theory.KitaevCut.LocalFlip
