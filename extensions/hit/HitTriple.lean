import HitEven

/-!
# A return channel through a fixed triple
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

def triple (j : Fin (n+3)) : Config n := turn j (point j)

theorem triple_off (j : Fin (n+3)) : singles n (triple j) = 0 := by
  rw [triple,pair_entry]
  simp [(right_distinct j).1.symm,(right_distinct j).2.symm]

theorem triple_mask (j : Fin (n+3)) (v : Vec n) : mask v (triple j) = v (triple j) := by
  simp [mask,triple_off]

theorem idle_bound (hs : 0 ≤ s) (i j : Fin (n+3)) :
    1+2*s - (if j=i then 1+2*s else 0) - (if j=i+1 then 1+2*s else 0)
      - (if j=i+1+1 then 1+2*s else 0) ≤ idle s ((triple i).1 j) := by
  by_cases he : j=i ∨ j=i+1 ∨ j=i+1+1
  · unfold idle
    rcases he with h|h|h <;> rw [ite_eq_left h] <;> split_ifs <;> linarith
  push Not at he
  obtain ⟨h1,h2,h3⟩ := he
  simp [h1,h2,h3,triple,turn,pairFlip,flip_other,idle,bit_zero]

theorem term_positive (hs : 0 < s) (u : Config n) (j : Fin (n+3)) {v : Vec n} (hv : 0 ≤ v) :
    idle s (u.1 j) * v u + jump s (u.1 j) * v (turn j u) ≥ 0 := by
  have h1 : 0 ≤ v u := hv _
  have h2 : 0 ≤ v (turn j u) := hv _
  unfold idle jump
  split <;> positivity

theorem enter (ha : α ∈ Ioo (0:ℝ) (1/2)) (i : Fin (n+3)) :
    0 < inside α n 0 (triple i) := by
  have hs := parameter_pos ha
  rw [inside,piece,triple_mask,step,Pi.smul_apply,smul_eq_mul,kernel_row]
  refine mul_pos (inv_pos.mpr (factor_pos hs.le _)) (Finset.sum_pos'
    (fun j _ => term_positive hs _ j (singles_nonneg n)) ⟨i,Finset.mem_univ _,?_⟩)
  rw [triple_off,mul_zero,zero_add,triple,turn_twice,single_point,mul_one]
  unfold jump
  split <;> positivity

def hold (α : ℝ) (n : ℕ) := (1-(1-2*α)^2) * n / ((n+3:ℕ):ℝ)

theorem stay (ha : α ∈ Ioo (0:ℝ) (1/2)) (i : Fin (n+3)) {v : Vec n} (hv : 0 ≤ v) :
    hold α n * v (triple i) ≤ step α v (triple i) := by
  have hs := parameter_pos ha
  let s := parameter α
  let u := triple i
  have he : ((n:ℝ)*(1+2*s))*v u ≤ (kernel s n *ᵥ v) u := by
    rw [kernel_row]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (mul_le_mul_of_nonneg_right (idle_bound hs.le i j) (show 0 ≤ v u from hv u)).trans
        (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ jump s (u.1 j) by
          dsimp [s,jump];split <;> positivity) (show 0 ≤ v (turn j u) from hv _))))
    rw [← Finset.sum_mul] at hh
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
    convert hh using 2
    push_cast
    ring
  rw [step,Pi.smul_apply,smul_eq_mul]
  have h : hold α n = (Survival.factor s n)⁻¹ * (n * (1+2*s)) := by
    have := ha.1
    unfold hold Survival.factor
    dsimp only [s,parameter]
    field_simp
    ring
  rw [h,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (factor_pos hs.le _).le)

end
end Theory.KitaevPauli.Ring.Hit
