import SaddleMode

/-!
# Continuity of the unit mode without an eigenvector selection assumption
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

def unitVec (v : Vec n) := (√(v ⬝ᵥ v))⁻¹ • v

theorem unit_smul (hu : u ⬝ᵥ u = 1) (ha : 0 < a) : unitVec (a • u) = u := by
  rw [unitVec,smul_dotProduct,dotProduct_smul,hu,smul_eq_mul,smul_eq_mul,mul_one,
    Real.sqrt_mul_self ha.le,inv_smul_smul₀ ha.ne']

theorem unit_cont (hu : u ⬝ᵥ u = 1) : ContinuousAt (unitVec (n:=n)) u := by
  have hc : Continuous (fun v : Vec n => v ⬝ᵥ v) := continuous_id.dotProduct continuous_id
  exact (hc.sqrt.continuousAt.inv₀ (by simp [hu])).smul continuousAt_id

theorem mode_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (mode n) t := by
  let A := fun x => shift (PairDecay.plain n x) (projector n t)
  let v := fun x => (A x)⁻¹ *ᵥ mode n t
  have hA : ContinuousAt A t :=
    (continuousAt_const.sub (plain_cont hn ht)).add continuousAt_const
  have hv : ContinuousAt v t := by
    have hc : Continuous (fun M : Mat n => M *ᵥ mode n t) :=
      continuous_id.matrix_mulVec continuous_const
    have hi : ContinuousAt Inv.inv (A t) := inv_continuous (mode_shift ht n)
    exact hc.continuousAt.comp (hi.comp hA)
  have hd : ∀ᶠ x in 𝓝 t, IsUnit (A x).det := by
    have hd' : Continuous (fun M : Mat n => M.det) := continuous_id.matrix_det
    have H : ContinuousAt (fun x => (A x).det) t := hd'.continuousAt.comp hA
    filter_upwards [H.eventually (isOpen_ne.mem_nhds (mode_shift ht n).ne_zero)]
      with x hx
    exact IsUnit.mk0 _ hx
  have h0 : v t = mode n t := by
    unfold v A
    rw [mode_identity ht ht (mode_shift ht n),(mode_good ht n).unit,inv_one,one_smul]
  have he : (fun x => unitVec (v x)) =ᶠ[𝓝 t] mode n := by
    filter_upwards [hd,Ioi_mem_nhds ht] with x hx hx'
    change 0 < x at hx'
    unfold v A
    rw [mode_identity ht hx' hx,unit_smul (mode_good hx' n).unit
      (inv_pos.mpr (overlap_pos ht hx' n))]
  exact ((unit_cont (show v t ⬝ᵥ v t = 1 by rw [h0,(mode_good ht n).unit])).comp hv).congr he

theorem proj_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (projector n) t := by
  have hc : Continuous (fun u : Vec n => vecMulVec u u) :=
    continuous_id.matrix_vecMulVec continuous_id
  exact hc.continuousAt.comp (mode_cont hn ht)

end
end Theory.KitaevCut.Saddle
