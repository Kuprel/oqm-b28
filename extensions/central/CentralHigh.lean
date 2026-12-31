import CentralSmall
import CentralIndex

/-!
# Every zero gives a lower bound at the prescribed index
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem high_iff (hx : x ∈ Ioo (0:ℝ) 1) (n j : ℕ) :
    High n j ↔ prob (trials n) j x ≤ (2:ℝ)^(32*(n+3)) * scaled n j x := by
  have hp : 0 < profile j (trials n-j) x :=
    mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  rw [prob,scaled,← mul_assoc,mul_le_mul_iff_left₀ hp,← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_comm ((trials n).choose j : ℝ)]
  have h : reference n j = (n+3)^(steps n) * (trials n).choose j := rfl
  rw [High,h,amount]
  norm_cast

theorem scaled_large (hx : x ∈ Ioc (0:ℝ) (1/12)) (hz : densityE ((1-x)/2) = 0)
    (hl : 27*(n+3) < focus n x) :
    1 ≤ (2:ℝ)^(32*(n+3)) * scaled n (focus n x) x := by
  have ha := Ioc_subset_Icc_self hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  obtain ⟨i,hi,h⟩ := big_piece (Ioo_subset_Ico_self hx') hz n
  have hj := index_lt n ha
  have h1 := index_left n hx.1.le
  have h2 := (index_right n x).le
  have he := piece_before ha hi h hl h2
  have hi' : 5*i ≤ steps n := (Nat.mul_le_mul_left 5 he).trans (index_short n ha)
  have hu := cheap_fill hx' hx.2 hl hj h1 h2 he hi' h
  have hp : 1 ≤ (2:ℝ)^(3*(n+3)) * piece n i x := by
    rw [pow_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_pow,show (2:ℝ)^3*(1/8)=1 by norm_num,one_pow]
  have hm := mul_le_mul hp hu zero_le_one (zero_le_one.trans hp)
  rw [one_mul,mul_mul_mul_comm,← pow_add,show 3*(n+3)+29*(n+3) = 32*(n+3) by omega] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (fill (Ioo_subset_Icc_self hx') he hj.le) (by positivity))

theorem high_of_zero (hx : x ∈ Icc (0:ℝ) (1/12)) (hz : densityE ((1-x)/2) = 0)
    (n : ℕ) : High n (focus n x) := by
  rcases le_or_gt (focus n x) (27*(n+3)) with h|h
  · exact high_short (index_short n hx) h
  have hx0 : 0 < x := by
    by_contra! hx'
    have he : x = 0 := le_antisymm hx' hx.1
    simp [he,focus] at h
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx0,by linarith [hx.2]⟩
  exact (high_iff hi _ _).mpr ((prob_le (Ioo_subset_Icc_self hi) (index_mode n hx).1).trans
    (scaled_large ⟨hx0,hx.2⟩ hz h))

end
end Theory.KitaevPauli.Ring.Central
