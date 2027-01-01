import FrontMirrorSum

/-!
# Paired vectors and the strictly positive endpoint contribution
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Theory.KitaevCut.FrontMirror
open ReflectCut Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization Prefix
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ}

variable {u : V n}

theorem dual (ht : 0 < t) (hu : Good (D t n) u 0) (h : i ≤ n) :
    walsh n (part t u i) = back t u (n-i) := by
  rw [turn_part t h,fixed ht hu,hu.eig,zero_smul,zero_add]

theorem bonds (ht : 0 < t) (hu : Good (D t n) u 0) (h : i ≤ n) :
    bond t u i + bond t u (n-i) = 1+t := by
  have e := ReflectCut.iso (axis u i) (part t u i)
  rw [turn_axis h,fixed ht hu,dual ht hu h,back_dot hu] at e
  rw [bond,← e]
  ring

theorem levels (ht : 0 < t) (hu : Good (D t n) u 0) (h : i ≤ n) :
    level t u i - (bond t u i)^2 = level t u (n-i) - (bond t u (n-i))^2 := by
  have e := ReflectCut.iso (part t u i) (part t u i)
  rw [dual ht hu h,back,dotProduct_sub,sub_dotProduct,sub_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_dotProduct,axis_unit hu,
    dotProduct_smul,dotProduct_comm (part t u (n-i))] at e
  have f := bonds ht hu h
  rw [show bond t u i = 1+t - bond t u (n-i) by linarith]
  simp only [smul_eq_mul] at e
  unfold level bond
  rw [← e]
  ring

theorem pair_value (ht : 0 < t) (hu : Good (D t n) u 0) (h : i ≤ n) :
    value t u (n-i) + value t u i = (1+t) * (u ⬝ᵥ axis u i) := by
  have e := pair t h u
  rwa [fixed ht hu,hu.eig,zero_smul,dotProduct_zero,zero_add] at e

def innerSum (t : ℝ) (x : V n) := ∑ i ∈ range (n-1), value t x (i+1)

theorem edges (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u 0) :
    total t u = innerSum t u + (1+t) * (u ⬝ᵥ (T n *ᵥ u)) := by
  have f := pair_value ht hu (Nat.zero_le n)
  rw [Nat.sub_zero,axis,spin_start] at f
  rw [total,innerSum,sum_range_succ,← f]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ' (value t u),Nat.succ_sub_one]
  ring

theorem price (ht : 0 < t) (hu : Good (D t n) u 0) :
    0 < (1+t) * (u ⬝ᵥ (T n *ᵥ u)) := by
  apply mul_pos (by linarith only [ht])
  simpa only [OneField.first] using OneField.first_pos ht hu

end
end Theory.KitaevCut.FrontMirror
