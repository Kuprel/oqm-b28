import ArmPairCone

/-! The even section has strictly more mass. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem vac_even (n : ℕ) : parity n (vac n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem lower (ht : 0 < t) (h : Coupled t s u v) :
    (s+t)*(v ⬝ᵥ v) < u ⬝ᵥ (arm t n *ᵥ v) := by
  rw [symm_dot (has_site ht n).choose_spec.dsym]
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨vac n,Finset.mem_univ _,?_⟩
  · rw [(relations h i).1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rcases signs i with h|h <;> linarith)
        (h.right_pos i).le) (h.right_pos i).le
  · rw [(relations h _).1,vac_even,← mul_assoc]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith) (h.right_pos _)) (h.right_pos _)

theorem upper (h : Coupled t s u v) :
    u ⬝ᵥ (arm t n *ᵥ v) ≤ (s-t)*(u ⬝ᵥ u) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(relations h i).2,← mul_assoc,mul_comm (u i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by rcases signs i with h|h <;> linarith)
      (h.left_pos i).le) (h.left_pos i).le

theorem margin (ht : 0 < t) (h : Coupled t s u v) :
    t < s*(u ⬝ᵥ u - v ⬝ᵥ v) := by
  linarith only [(lower ht h).trans_le (upper h),congrArg (fun r : ℝ => t*r) h.unit]

theorem heavier (ht : 0 < t) (hs : 0 < s) (h : Coupled t s u v) :
    v ⬝ᵥ v < u ⬝ᵥ u :=
  sub_pos.mp (pos_of_mul_pos_right (ht.trans (margin ht h)) hs.le)

def mix (u v : V n) := u ⬝ᵥ (direction n *ᵥ v)

theorem forced (ht : 0 < t) (hs : 0 < s) {w : V (n+1)}
    (hw : Good (arm t (n+1)) w s) (hz : slope w ≤ -2*K) :
    mix (part false w) (part true w) < -K := by
  unfold mix
  have hm := heavier ht hs (sections ht hw)
  linarith only [slope_pair w,hz,hm]

theorem forced_edge (ht : 0 < t) {w : V (n+1)}
    (hw : Good (arm t (n+1)) w (2+t)) (hz : slope w ≤ 1) :
    (2+2*t)*mix (part false w) (part true w) <
      part false w ⬝ᵥ (arm t n *ᵥ part true w) := by
  have h := sections ht hw
  have h1 : mix (part false w) (part true w) ≤ part true w ⬝ᵥ part true w := by
    unfold mix
    linarith only [slope_pair w,hz,h.unit]
  have h2 := lower ht h
  rw [show 2+t+t=2+2*t by ring] at h2
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2+2*t)).trans_lt h2

end
end Theory.KitaevCut.ArmPair
