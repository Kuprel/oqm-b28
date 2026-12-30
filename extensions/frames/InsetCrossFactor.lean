import InsetCrossSector

/-!
# The rectangular crossing block on the projected columns
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped Kronecker
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable {m : Model I J} {k : Model X Y} {c : Row}
variable {P : Matrix I X ℝ} {N : Matrix J Y ℝ}

structure Expansion (m : Model I J) (k : Model X Y) (P : Matrix I X ℝ)
    (N : Matrix J Y ℝ) : Prop where
  left : Frame m.data.a k.data.a P
  right : Frame m.data.b k.data.b N
  first : m.Y = P * k.Y * Pᵀ
  second : m.data.base = N * k.data.base * Nᵀ
  joint : m.correction = (P ⊗ₖ N) * k.correction * (P ⊗ₖ N)ᵀ

theorem Expansion.outside (e : Expansion m k P N) (s : ℝ) (i : m.Slot s) (x : X × Y)
    (h : ¬k.retained s x) : (P ⊗ₖ N) i.val x = 0 := by
  by_contra hn
  exact h ((matching e.left e.right s i.val x hn).mp i.property)

theorem Expansion.restrict (e : Expansion m k P N) (U : Joint X Y) (s t : ℝ) :
    ((P ⊗ₖ N) * U * (P ⊗ₖ N)ᵀ).submatrix (fun i : m.Slot s => i.val) (fun j : m.Slot t => j.val) =
    part m k P N s * U.submatrix (fun i : k.Slot s => i.val) (fun j : k.Slot t => j.val) * (part m k P N t)ᵀ := by
  ext i j
  simp only [submatrix_apply,Matrix.mul_apply,transpose_apply]
  rw [restrict_sum (k.retained t) _ (by
    intro x hx
    rw [e.outside t j x hx]
    ring)]
  apply sum_congr rfl
  intro x _
  congr 1
  exact restrict_sum (k.retained s) _ (by
    intro y hy
    rw [e.outside s i y hy]
    ring)

variable [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]

theorem Expansion.factor (e : Expansion m k P N) (h : m.Valid c) (hv : k.data.b.Stable)
    (d : m.Solves) (t : k.Solves) :
    m.block d = part m k P N (-1) * k.block t * (part m k P N 1)ᵀ := by
  rw [Model.block,Model.block,e.joint,e.first,e.second,
      cross e.left e.right h.leftStable hv d.joint_spec t.joint_spec,
      ← Matrix.sub_mul,← Matrix.mul_sub]
  exact e.restrict _ _ _

end
end Theory.KitaevCut.Inset.Ends.Project
