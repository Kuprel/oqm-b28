import LightWalkSite

/-! Changing from the symmetric kernel to motion on sets of sites. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def scale (s : ℝ) := 1+2*s
def slow (s : ℝ) := 1/scale s
def field (s : ℝ) := s/scale s

theorem scale_pos (hs : 0 ≤ s) : 0 < scale s := by unfold scale; positivity
theorem slow_pos (hs : 0 ≤ s) : 0 < slow s := by exact div_pos one_pos (scale_pos hs)
theorem slow_le (hs : 0 ≤ s) : slow s ≤ 1 := by
  rw [slow,div_le_iff₀ (scale_pos hs),scale]
  linarith
theorem field_nonneg (hs : 0 ≤ s) : 0 ≤ field s := div_nonneg hs (scale_pos hs).le

theorem split_kernel (s : ℝ) (f : Config n → ℝ) (u : Config n) :
    (kernel s n *ᵥ f) u =
      ∑ v : Site n, (plain v f u + along v (fun w => s*f w) u + against v (fun w => s*f w) u) := by
  let b := fun v : Site n => if u.1 v = 0 then 0 else 2*s*f u
  have hb : (∑ v, b v) = ∑ v, b (v+1) := (Equiv.sum_comp (Equiv.addRight 1) b).symm
  rw [kernel_row]
  calc
    _ = ∑ v, (plain v f u + s*f (turn v u) + b v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold plain b idle jump
      split <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib,hb,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold along against b
      split <;> ring

theorem read_scale (S : Mask n) (s : ℝ) (f : Config n → ℝ) :
    readout S (fun u => s*f u) = s*readout S f := by
  rw [readout,readout,Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _

theorem read_step (hs : 0 ≤ s) (S : Mask n) (v : Site n) (f : Config n → ℝ) :
    Triple S v f (fun u => s*f u) (fun u => s*f u) =
    scale s * (weight (slow s) S v * readout (motion v S) f +
      field s * readout (swapBit S (v+1)) f) := by
  have h0 := (scale_pos hs).ne'
  by_cases h : hit S v
  · rw [same _ _ _ _ _ (hit_phase _ _ h)]
    simp only [motion,weight,h,ite_true,read_scale,field]
    field_simp
    unfold scale
    ring
  · rw [opposite _ _ _ _ _ (miss_phase _ _ h)]
    simp only [motion,weight,h,Bool.false_eq_true,ite_false,read_scale,field,slow]
    field_simp

theorem read_walk (hs : 0 ≤ s) (S : Mask n) (f : Config n → ℝ) :
    readout S (kernel s n *ᵥ f) =
      ∑ v, scale s * (weight (slow s) S v * readout (motion v S) f +
        field s * readout (swapBit S (v+1)) f) := by
  simp only [← read_step hs]
  simp only [Triple,readout,split_kernel,Finset.mul_sum,
    ← Finset.sum_add_distrib,mul_add]
  rw [Finset.sum_comm]

end
end Theory.KitaevPauli.Ring.LightWalk
