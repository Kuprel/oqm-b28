import SaddleReal

/-!
# The varying walk and its unit eigenvector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

def mode (n : ℕ) (t : ℝ) : Vec n :=
  if h : 0 < t then (witness n h).choose else 0

theorem mode_good (ht : 0 < t) (n : ℕ) : Good (D t n) (mode n t) (signed n t) := by
  rw [mode,dite_eq_left ht]
  exact (witness n ht).choose_spec

theorem mode_pos (ht : 0 < t) (n : ℕ) (i : Cube n) : 0 < mode n t i :=
  (mode_good ht n).pos (site ht n).neg (site ht n).conn i

def projector (n : ℕ) (t : ℝ) := project (mode n t)

theorem plain_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (PairDecay.plain n) t := by
  have h : ContinuousAt (fun x => (growth n x)⁻¹ •
      (realOf (natural n) + x • realOf (PinRow.marked n))) t :=
    ((growth_cont hn ht).inv₀ (growth_pos ht n).ne').smul
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  change ContinuousAt (fun x => (growth n x)⁻¹ • walk n x) t
  simp_rw [split_walk]
  exact h

theorem plain_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun j : ℕ => PairDecay.plain n t ^ j) atTop (𝓝 (projector n t)) :=
  Drift.step_limit ht (mode_good ht n)

theorem right_fixed (ht : 0 < t) (n : ℕ) :
    projector n t * PairDecay.plain n t = projector n t := by
  have h := (plain_limit ht n).mul_const (PairDecay.plain n t)
  simp only [← pow_succ] at h
  exact tendsto_nhds_unique h ((plain_limit ht n).comp (tendsto_add_atTop_nat 1))

theorem idem (ht : 0 < t) (n : ℕ) : projector n t * projector n t = projector n t := by
  rw [projector,project,vecMulVec_mul_vecMulVec,(mode_good ht n).unit,one_smul]

theorem mode_shift (ht : 0 < t) (n : ℕ) :
    IsUnit (shift (PairDecay.plain n t) (projector n t)).det :=
  shift_det (right_fixed ht n) (idem ht n) (plain_limit ht n)

theorem overlap_pos (ht : 0 < t) (hx : 0 < x) (n : ℕ) :
    0 < mode n t ⬝ᵥ mode n x :=
  Finset.sum_pos' (fun i _ => (mul_pos (mode_pos ht n i) (mode_pos hx n i)).le)
    ⟨vac n,mem_univ _,mul_pos (mode_pos ht n _) (mode_pos hx n _)⟩

theorem mode_identity (ht : 0 < t) (hx : 0 < x)
    (hd : IsUnit (shift (PairDecay.plain n x) (projector n t)).det) :
    (shift (PairDecay.plain n x) (projector n t))⁻¹ *ᵥ mode n t =
      (mode n t ⬝ᵥ mode n x)⁻¹ • mode n x := by
  apply (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hd))
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,one_mulVec,mulVec_smul,
    shift,add_mulVec,sub_mulVec,one_mulVec,(plain_ready hx (mode_good hx n)).1,
    sub_self,zero_add,projector,project_act,inv_smul_smul₀ (overlap_pos ht hx n).ne']

end
end Theory.KitaevCut.Saddle
