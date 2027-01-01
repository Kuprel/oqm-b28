import ReflectCutCharge

/-!
# Positive ground vectors are fixed by reflection
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {u : V n}

theorem positive (ht : 0 < t) (hu : Good (D t n) u s) :
    0 < walsh n u (vac n) := by
  rw [vacuum]
  exact mul_pos (pow_pos f_pos _) (Finset.sum_pos
    (fun x _ => hu.pos (site ht n).neg (site ht n).conn x) Finset.univ_nonempty)

theorem fixed (ht : 0 < t) (hu : Good (D t n) u s) : walsh n u = u := by
  have st := site ht n
  have hp := hu.pos st.neg st.conn
  let v := walsh n u
  have hv : (D t n * D t n) *ᵥ v = (s^2) • v := by
    have e : D t n *ᵥ v = s • v := by
      unfold v
      rw [← wD,hu.eig,wscale]
    rw [← mulVec_mulVec,e,mulVec_smul,e,smul_smul,pow_two]
  obtain ⟨x,_,least⟩ := Finset.exists_min_image Finset.univ (fun x => v x / u x)
    Finset.univ_nonempty
  let c := v x / u x
  have eq : v - c • u = 0 := by
    by_contra ne
    refine absurd (pos_of_nonneg st.neg st.conn (E := s^2) (fun y => ?_) ne ?_ x) ?_
    · have := (le_div_iff₀ (hp y)).mp (least y (Finset.mem_univ _))
      simpa [c] using this
    · rw [mulVec_sub,hv,mulVec_smul,hu.sq,smul_sub,smul_comm]
    · simp [c,div_mul_cancel₀ _ (hp x).ne']
  have hw : v = c • u := sub_eq_zero.mp eq
  have norm : v ⬝ᵥ v = 1 := (iso u u).trans hu.unit
  rw [hw,dotProduct_smul,smul_dotProduct,hu.unit,smul_eq_mul,smul_eq_mul,mul_one] at norm
  have hc : 0 < c := by
    have hpos : 0 < v (vac n) := positive ht hu
    rw [hw,Pi.smul_apply,smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos (hp _).le
  have one : c = 1 := by nlinarith
  change v = u
  rw [hw,one,one_smul]

theorem vacuum_sum (ht : 0 < t) (hu : Good (D t n) u s) :
    u (vac n) = f^n * (∑ z, u z) := by
  have h := vacuum u
  rw [fixed ht hu] at h
  exact h

end
end Theory.KitaevCut.ReflectCut
