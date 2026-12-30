import InsetWaveCenter

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin
variable {a : Rotor} (m : ℕ)

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Fin.sum_univ_succ]

theorem dot_83 (r : ℝ) (c v : Vector83) :
    r * (c ⬝ᵥ v) = ∑ j, r * v j * c j := by
  rw [dotProduct_comm, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem choose_true (h : a.Ready) (w : Word) :
    a.field m 0 (grow a.left true w) = a.r.val * coord a.r.val (value a.v) w := by
  rw [field_grow,← Ready.center_stop m h w]
  norm_num [exit,link,sum_five,dot_83,lastVec,firstVec,qvec]

theorem choose_false (w : Word) :
    a.field m 0 (grow a.left false w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,sum_five]

theorem baseL_true (h : a.Ready) (hl : a.left = true) (w : Word) :
    a.field m 1 (grow a.left true w) = a.r.val * coord a.r.val (stripRight (value a.v)) w := by
  rw [field_grow,← Ready.center_first m h hl w]
  norm_num [exit,link,hl,signL,sum_five,dot_83,lastVec,firstVec,qvec]

theorem baseL_false (hl : a.left = true) (w : Word) :
    a.field m 1 (grow a.left false w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,hl,signL,sum_five]

theorem baseR_true (hl : a.left = false) (w : Word) :
    a.field m 1 (grow a.left true w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,hl,signL,sum_five]

theorem baseR_false (h : a.Ready) (hl : a.left = false) (w : Word) :
    a.field m 1 (grow a.left false w) = a.r.val * coord a.r.val (value a.v) w := by
  rw [field_grow,← Ready.center_stop m h w]
  norm_num [exit,link,hl,signL,sum_five,dot_83,lastVec,firstVec,qvec]

theorem termL_true (h : a.Ready) (hl : a.left = true) (w : Word) :
    a.field m 2 (grow a.left true w) = a.r.val * eps.val * coord a.r.val (run back (value a.v)) w +
      2*a.r.val*a.field m 1 w := by
  rw [field_grow,← Ready.center_back m h hl w]
  norm_num [exit,link,hl,signL,sum_five,dot_83,lastVec,firstVec,qvec]
  simp only [← mul_assoc,mul_comm a.r.val (2:ℝ)]

theorem termL_false (hl : a.left = true) (w : Word) :
    a.field m 2 (grow a.left false w) = 2*a.r.val*a.field m 0 w := by
  rw [field_grow]
  norm_num [exit,link,hl,signL,sum_five]
  exact Or.inl (mul_comm _ _)

theorem termR_true (h : a.Ready) (hl : a.left = false) (w : Word) :
    a.field m 2 (grow a.left true w) = a.r.val * eps.val * coord a.r.val (leftRun (value a.v)) w -
      2*a.r.val*a.field m 1 w := by
  rw [field_grow,← Ready.center_front m h hl w]
  norm_num [exit,link,hl,signL,sum_five,dot_83,lastVec,firstVec,qvec]
  simp only [sub_eq_add_neg,← mul_assoc,mul_comm a.r.val (2:ℝ)]

theorem termR_false (hl : a.left = false) (w : Word) :
    a.field m 2 (grow a.left false w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,hl,signL,sum_five]

theorem repeatR_true (hl : a.left = false) (w : Word) :
    a.field m 3 (grow a.left true w) = a.field m 0 w := by
  rw [field_grow]
  norm_num [exit,link,hl,signL,sum_five]

theorem repeatR_false (hl : a.left = false) (w : Word) :
    a.field m 3 (grow a.left false w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,hl,signL,sum_five]

theorem vanish_true (w : Word) :
    a.field m 4 (grow a.left true w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,sum_five]

theorem vanish_false (w : Word) :
    a.field m 4 (grow a.left false w) = 0 := by
  rw [field_grow]
  norm_num [exit,link,sum_five]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
