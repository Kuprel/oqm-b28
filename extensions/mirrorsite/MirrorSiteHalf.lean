import MirrorSitePair
import TiltFieldTest

/-!
# One obstruction in each half if the bulk density turns positive again
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.MirrorSite
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open TiltField

variable {u : V n}

def directed (t : ℝ) (n i : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (chargeAt t r n i).det = 0

theorem directed_of_neg (hn : i < n) (ht : 0 < t)
    (hu : Good (D t n) u 0) (hs : u ⬝ᵥ (spin n i *ᵥ u) < 0) :
    directed t n i := by
  obtain ⟨r,hr,v,hv,_⟩ := new_zero ht hn hu hs
  exact ⟨r,hr,Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,
    fun e => (hv.pos (vac n)).ne' (congrFun e _),by rw [hv.eig,zero_smul]⟩⟩

def turns (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), ∃ u, Good (D t n) u 0 ∧
    ∃ i : ℕ, 0 < i ∧ 2*i ≤ n ∧
      u ⬝ᵥ (spin n i *ᵥ u) < 0 ∧ u ⬝ᵥ (spin n (n-i) *ᵥ u) < 0 ∧
      directed t n i ∧ directed t n (n-i) ∧
      ∃ r ∈ Ioo 0 (1-t), (changeField t r n i).det = 0 ∧
        (changeField t r n (n-i)).det = 0

theorem half (h : OneField.obstruction n) : turns n := by
  obtain ⟨t,hi,i,hp,hn,_,_,u,_,hu,_,hs,-⟩ := h
  have ht := (firstRoot_least n).1.1.trans hi.1
  obtain ⟨j,hj,hb,hv⟩ : ∃ j : ℕ, 0 < j ∧ 2*j ≤ n ∧ u ⬝ᵥ (spin n j *ᵥ u) < 0 := by
    by_cases a : 2*i ≤ n
    · exact ⟨i,hp,a,hs⟩
    · rw [pair hn.le ht hu] at hs
      exact ⟨n-i,by omega,by omega,hs⟩
  have hjn : j < n := by omega
  have hm := hv
  rw [pair hjn.le ht hu] at hm
  obtain ⟨r,hr,v,hw,_⟩ := another ht hu hv
  have hz : (changeField t r n j).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hw.ne,by rw [hw.eig,zero_smul]⟩
  exact ⟨t,hi,u,hu,j,hj,hb,hv,hm,directed_of_neg hjn ht hu hv,
    directed_of_neg (by omega) ht hu hm,r,⟨hr.1,strict_bound ht hr.1 hj hjn.le hw⟩,
    hz,field_zero t r hjn.le hz⟩

end
end Theory.KitaevCut.MirrorSite
