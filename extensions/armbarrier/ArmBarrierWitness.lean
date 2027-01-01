import ArmBarrierTest

/-! A matrix witness may use the exact signed value without any sign restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmBarrier
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

def checkAt (t s B : ℝ) (X : Mat n) :=
  ∀ i j, delta t s X i j + delta t s X j i ≤ target t 0 B n i j

theorem checked {X : Mat n} (ht : 0 < t) (hu : Good (arm t n) u s) (hc : checkAt t s b X) :
    -b ≤ slope u := by
  have h : 0 ≤ u ⬝ᵥ ((target t 0 b n - (delta t s X + (delta t s X)ᵀ)) *ᵥ u) :=
    quadratic_nonneg hu.nonneg fun i j => sub_nonneg.mpr (hc i j)
  rw [sub_mulVec,dotProduct_sub,target_form hu,paired,delta_form ht hu,sub_self,zero_mul] at h
  linarith only [h]

theorem single_of_matrices {ε : ℝ}
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hh : 0 < H) (hs : 1/2 ≤ H^2) (he : 0 < ε) (B : ℝ)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ s ∈ Ioo H (H+ε), ∃ X : Mat n, checkAt t s B X) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply ArmBarrier.single hp hh hs he (-B)
  refine hc.mono fun n hn t ht u s hs' hu => ?_
  obtain ⟨X,hX⟩ := hn t ht s hs'
  exact checked (lt_trans (by norm_num) ht.1) hu hX

theorem unit_strip
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) (B : ℝ)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ s ∈ Ioo (1:ℝ) (1001/1000),
      ∃ X : Mat n, checkAt t s B X) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  have he : (1:ℝ) + 1/1000 = 1001/1000 := by norm_num
  apply single_of_matrices hp (H:=1) (ε:=1/1000) (by norm_num) (by norm_num) (by norm_num) B
  rwa [he]

end
end Theory.KitaevCut.ArmBarrier
