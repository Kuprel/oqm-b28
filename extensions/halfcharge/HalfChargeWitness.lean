import HalfChargeInterval

/-!
# Additional restrictions from the original kernel and the sign of the lift
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def candidate (t : ℝ) (i : ℕ) (u z : Cube n → ℝ) : Prop :=
  z ∈ sector n i ∧ u ⬝ᵥ z = 0 ∧ ∀ j, 0 < (liftMatrix t n i *ᵥ z) j

theorem different (h : candidate t i u z) : z ≠ 0 := by
  intro hz
  have p := h.2.2 (vac n)
  rw [hz,mulVec_zero] at p
  exact lt_irrefl (0:ℝ) p

theorem inherited (ht : 0 < t) (hi : i < n)
    (hv : Positive (chargeAt t r n i) v 0) (ho : u ⬝ᵥ (raise n i *ᵥ v) = 0) :
    candidate t i u (raise n i *ᵥ v) := by
  have h := hv.eig
  rw [zero_smul] at h
  refine ⟨projected v i,ho,?_⟩
  rw [extract ht hi h]
  exact hv.pos

theorem perpendicular (ht : 0 < t) (hu : Good (D t n) u 0)
    (i : ℕ) (z : Cube n → ℝ) :
    u ⬝ᵥ (small t n i *ᵥ z) = 0 := by
  rw [small,← mulVec_mulVec,symm_dot (site ht n).dsym,hu.eig,zero_smul,zero_dotProduct]

theorem eigen_range (ht : 0 < t) (hp : 0 < i) (hi : i < n)
    (hz : candidate t i u z) (he : small t n i *ᵥ z = (-r) • z) :
    t * r < 1 - t^2 :=
  range_bound ht hp hi hz.2.2 (reverse_map ht hi hz.1 he)

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), ∃ i : ℕ, 0 < i ∧ i < n ∧
    ∃ u z : Cube n → ℝ, Good (D t n) u 0 ∧ candidate t i u z ∧
    ∃ r : ℝ, 0 < r ∧ t*r < 1-t^2 ∧ small t n i *ᵥ z = (-r) • z

theorem reduce (h : TiltField.failure n) : obstruction n := by
  obtain ⟨t,ht,i,hp,hi,r,hr,u,v,hu,hv,ho,_⟩ := h
  have ht0 := (firstRoot_least n).1.1.trans ht.1
  have hx := inherited ht0 hi hv ho
  have hq := hv.eig
  rw [zero_smul] at hq
  have he := forward ht0 hi hq
  exact ⟨t,ht,i,hp,hi,u,_,hu,hx,r,hr,eigen_range ht0 hp hi hx he,he⟩

end
end Theory.KitaevCut.HalfCharge
