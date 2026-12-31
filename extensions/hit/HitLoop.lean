import HitTotal

/-!
# The one-step return and the total weight of longer excursions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem bit_zero (i j : Fin (n+3)) : (point i).1 j = 0 ↔ j=i := by
  by_cases h : j=i
  · subst j
    simp only [point,flip_same,vac,show (1:Fin 2)+1=0 by decide]
  simp [point,flip_other h,vac,h]

theorem right_distinct (j : Fin (n+3)) :
    j ≠ j+1 ∧ j ≠ j+1+1 := by
  have h2 : (2 : Fin (n+3)) ≠ 0 := by
    have e : (2 : Fin (n+3)).val = 2 := Nat.mod_eq_of_lt (show 2 < n+3 by omega)
    exact Fin.val_ne_zero_iff.mp (by omega)
  rw [add_assoc,one_add_one_eq_two]
  exact ⟨fun h => one_ne_zero (add_eq_left.mp h.symm),fun h => h2 (add_eq_left.mp h.symm)⟩

theorem pair_entry (j i : Fin (n+3)) :
    singles n (turn j (point i)) =
      (if j+1=i then (1:ℝ) else 0) + (if j+1+1=i then (1:ℝ) else 0) := by
  have h := (right_distinct (j+1)).1
  by_cases h₁ : j+1=i
  · subst i
    have e : turn j (point (j+1)) = point (j+1+1) := by
      apply Subtype.ext
      simp only [turn,point,pairFlip,flip_twice]
    rw [e,single_point,ite_eq_left rfl,ite_eq_right h.symm,add_zero]
  rw [ite_eq_right h₁]
  by_cases h₂ : j+1+1=i
  · subst i
    have e : turn j (point (j+1+1)) = point (j+1) := by
      apply Subtype.ext
      funext l
      by_cases he : l=j+1+1
      · subst l
        simp only [turn,point,pairFlip,flip_same,flip_other h.symm]
        rw [add_assoc,show (1:Fin 2)+1=0 by decide,add_zero]
      simp only [turn,point,pairFlip,flip]
      split <;> simp_all
    rw [e,single_point,ite_eq_left rfl,zero_add]
  rw [ite_eq_right h₂,zero_add]
  rcases single_cases (turn j (point i)) with ⟨l,hl⟩|hz
  · have hv : (point l).1 (j+1) = 0 := by
      rw [hl]
      simp only [turn,pairFlip,point,flip_other h,flip_same,flip_other h₁,vac,
        show (1:Fin 2)+1=0 by decide]
    have hw : (point l).1 (j+1+1) = 0 := by
      rw [hl]
      simp only [turn,pairFlip,point,flip_same,flip_other h.symm,flip_other h₂,vac,
        show (1:Fin 2)+1=0 by decide]
    exact False.elim (h (((bit_zero _ _).mp hv).trans ((bit_zero _ _).mp hw).symm))
  exact hz

theorem loop_entry (s : ℝ) (i j : Fin (n+3)) :
    idle s ((point i).1 j) * singles n (point i) +
      jump s ((point i).1 j) * singles n (turn j (point i)) =
      (1+2*s) - (if j=i then 1+2*s else 0) +
        (if j+1=i then s else 0) + (if j+1+1=i then s else 0) := by
  simp only [single_point,pair_entry,idle,jump,bit_zero]
  by_cases h : j=i
  · subst j
    obtain ⟨h₁,h₂⟩ := right_distinct i
    simp [h₁.symm,h₂.symm]
  split_ifs <;> ring

theorem loop (s : ℝ) (i : Fin (n+3)) :
    (kernel s n *ᵥ singles n) (point i) = ((n+3:ℕ):ℝ) * (1+2*s) - 1 := by
  rw [kernel_row]
  have h (j i : Fin (n+3)) : j+1=i ↔ j=i-1 := eq_sub_iff_add_eq.symm
  simp only [loop_entry,h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem one_step (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    f α 1 n 1 = 1-(1-2*α)^2-(2*α)^2/((n+3:ℕ):ℝ) := by
  have he : mask (0:Vec n) = 0 := by ext; simp [mask]
  have hu := ha.1
  rw [f,first,first,he,add_zero,one_smul,step,Pi.smul_apply,smul_eq_mul,loop]
  unfold Survival.factor parameter
  field_simp
  ring

theorem excursion_total (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Tendsto (fun k => f α 1 n k - f α 1 n 1) atTop (𝓝 ((2*α)^2/((n+3:ℕ):ℝ))) := by
  have h := (total ha n).sub_const (f α 1 n 1)
  rw [one_step ha n,sub_sub_cancel] at h
  rwa [one_step ha n]

end
end Theory.KitaevPauli.Ring.Hit
