import ReturnRoot

/-!
# Characterizing every bulk zero by a scalar vacuum inequality
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


def Passed (t : ℝ) (n : ℕ) : Prop :=
  mass t n ^ (2*(n*n)) ≤ (4:ℝ)^n * count t n (n*n)

theorem strict_zero (ht : 0 < t) (h : bulk t = 0) (hn : 0 < n) :
    mass t n ^ (2*(n*n)) < (4:ℝ)^n * count t n (n*n) := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  have hl := strict ht h hu
  rw [signed_signal ht hu] at hl
  have hx : 2*((2*n:ℕ):ℝ)*(mass t n - top t n) < mass t n := by
    rw [top,sub_sub_cancel]
    push_cast
    have h₁ : 2 ≤ (3+t)^2 := by nlinarith
    rw [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n),h₁]
  have h₁ := from_small_loss hn (top_pos ht _) (mass_pos ht _) hx
  have h₂ := mul_le_mul_of_nonneg_left (sandwich ht n (n*n)).1
    (by positivity : (0:ℝ) ≤ 2^n)
  rw [← mul_assoc ((2:ℝ)^n) ((2:ℝ)^n),← mul_pow,show (2:ℝ)*2=4 by norm_num] at h₂
  exact h₁.trans_le h₂

theorem passed_of_zero (ht : 0 < t) (h : bulk t = 0) (n : ℕ) : Passed t n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp only [Passed,count,mul_zero,pow_zero,one_mul,one_mulVec]
    simp [blank]
  · exact (strict_zero ht h hn).le

theorem bound_of_passed (ht : 0 < t) (hn : 0 < n) (hp : Passed t n) :
    (t * signal t n)^2 ≤ 2*(3+t)^2 := by
  have h := hp.trans (mul_le_mul_of_nonneg_left (sandwich ht n (n*n)).2 (by positivity))
  have hl := to_small_loss hn (top_pos ht n) (mass_pos ht n) h
  rw [top,sub_sub_cancel,mass] at hl
  have ha : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  apply le_of_mul_le_mul_left _ (by linarith only [ha] : (0:ℝ) < n)
  linarith only [hl,mul_le_mul_of_nonneg_right ha (sq_nonneg (3+t))]

theorem zero_of_frequent (ht : 0 < t)
    (h : ∀ k : ℕ, ∃ n ≥ k, Passed t n) : bulk t = 0 := by
  apply bounded_forces_zero ht (2*(3+t)^2)
  intro k
  obtain ⟨n,hk,hh⟩ := h (k+1)
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  refine ⟨n,by omega,u,hu.unit,?_⟩
  rw [arm_value hu,signed_signal ht hu]
  exact bound_of_passed ht (by omega) hh

theorem zero_iff_all (ht : 0 < t) : bulk t = 0 ↔ ∀ n, Passed t n :=
  ⟨passed_of_zero ht,fun h => zero_of_frequent ht fun k => ⟨k,le_rfl,h k⟩⟩

theorem zero_iff_frequent (ht : 0 < t) :
    bulk t = 0 ↔ ∀ k : ℕ, ∃ n ≥ k, Passed t n :=
  ⟨fun h k => ⟨k,le_rfl,passed_of_zero ht h k⟩,zero_of_frequent ht⟩

end
end Theory.KitaevCut.Return
