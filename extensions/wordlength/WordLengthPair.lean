import WordLengthWord

/-! An unsigned lower bound for an arbitrary prefix sign and an arbitrary flip. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

def leftWord (n : ℕ) (l : List Bool) := output l (seed n false)
def rightWord (n : ℕ) (r : List Bool) := output r (seed n true)

theorem against (n : ℕ) (l r : List Bool) :
    0 ≤ leftWord n l ⬝ᵥ rightWord n r :=
  (built l (initial n false)).1.dot (built r (initial n true)).1

theorem compare (hi : i ≤ n) (j : ℕ) (l r : List Bool) :
    ((n:ℝ) - (charge l + charge r : ℕ)) * (leftWord n l ⬝ᵥ rightWord n r) ≤
    (n:ℝ) * (leftWord n l ⬝ᵥ mark n i (X j (rightWord n r))) := by
  have hl := built l (initial n false)
  have hr := built r (initial n true)
  have a := estimate (marked hi) (initial n false) (left_seed n i)
    hr (hr.1.X j) (hr.2.X j) l
  have b := estimate (pushed n j) (initial n true) (right_seed n j)
    hl hl.1 hl.2 r
  rw [mark_dot] at a
  rw [push_at,dotProduct_comm (output r _),dotProduct_comm (X _ _)] at b
  rw [leftWord,rightWord,Nat.cast_add]
  linarith only [a,b]

theorem link (hi : i ≤ n) (l r : List Bool) :
    ((n:ℝ) - (charge l + charge r : ℕ)) * (leftWord n l ⬝ᵥ rightWord n r) ≤
    (n:ℝ) * (leftWord n l ⬝ᵥ skip n i *ᵥ rightWord n r) := by
  rw [flip_bond]
  exact compare hi _ _ _

theorem nonneg (hn : 0 < n) (hi : i ≤ n) {l r : List Bool} (h : charge l + charge r ≤ n) :
    0 ≤ leftWord n l ⬝ᵥ skip n i *ᵥ rightWord n r := by
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  exact (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (against n l r)).trans (link hi l r)

theorem length (hn : 0 < n) (hi : i ≤ n) {l r : List Bool}
    (h : 4*(l.length+r.length) ≤ n) :
    0 ≤ applyWord (idle n) (move n) (seed n false) l ⬝ᵥ
      skip n i *ᵥ applyWord (idle n) (move n) (seed n true) r := by
  have a := at_most l
  have b := at_most r
  exact nonneg hn hi (l := l) (r := r) (by omega)

end
end Theory.KitaevCut.WordLength
