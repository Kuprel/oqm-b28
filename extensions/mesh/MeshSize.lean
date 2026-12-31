import ProbeInteger
import TiltError

/-!
# A failing index forces a large ring
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem large_focus (hx : x ∈ Icc (0:ℝ) (1/12))
    (hl : 27*(n+3) < focus n x) : 162 ≤ n+3 := by
  have h1 := (index_left n hx.1).trans
    (mul_le_mul_of_nonneg_left hx.2 (by positivity))
  have h2 : (27:ℝ)*((n+3:ℕ):ℝ)+1 ≤ focus n x := by
    exact_mod_cast Nat.succ_le_of_lt hl
  unfold steps at h1
  rw [Nat.cast_pow] at h1
  by_contra! h
  have h3 : ((n+3:ℕ):ℝ) < 162 := by exact_mod_cast h
  nlinarith only [h1,h2,mul_lt_mul_of_pos_left h3
    (by positivity : 0 < ((n+3:ℕ):ℝ))]

theorem failure_size (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : ¬ Test n α) :
    162 ≤ n+3 := by
  exact large_focus (transform_mem ha)
    (lt_of_not_ge fun h => hf (high_short (index_short n (transform_mem ha)) h))

theorem piece_number (hN : 162 ≤ N) : (N^2+1)*15^N ≤ 16^N := by
  induction N,hN using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h : ((j+1)^2+1)*15 ≤ (j^2+1)*16 := by
      nlinarith only [hj,Nat.mul_le_mul_right j hj]
    rw [pow_succ 15,pow_succ 16,mul_comm (15^j),← mul_assoc]
    apply (Nat.mul_le_mul_right (15^j) h).trans
    rw [mul_assoc,mul_comm 16,← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem piece_budget (hN : 162 ≤ n+3) :
    ((steps n+1:ℕ):ℝ) * (1/8:ℝ)^(n+3) ≤ (2/15:ℝ)^(n+3) := by
  have h : ((steps n+1:ℕ):ℝ)*15^(n+3) ≤ 16^(n+3) := by exact_mod_cast piece_number hN
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),← mul_pow]
  norm_num at h ⊢
  exact h

end
end Theory.KitaevPauli.Ring.Probe.Mesh
