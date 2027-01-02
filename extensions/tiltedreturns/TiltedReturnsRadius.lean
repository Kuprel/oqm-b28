import TiltedReturnsForm

/-! The skew term drops out of the quadratic form, even for different weights. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem diagonal_bound (hs : 0 ≤ s) (x : Config n → ℝ) :
    x ⬝ᵥ mat s n *ᵥ x ≤ (1+s)^2 * (x ⬝ᵥ x) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    have hr := row_zero n
    have hc : rows (mat 0 n)ᵀ 1 := by rw [symmetric];exact hr
    linarith only [form_bound (pos_mat le_rfl n) hr hc x x]
  let α := 1/(2*(1+s))
  have ha : α ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨by unfold α;positivity,?_⟩
    rw [show α = 1/(2*(1+s)) from rfl,div_lt_iff₀ (by positivity)]
    linarith
  have he : parameter α = s := by
    unfold parameter α
    field_simp
    ring
  obtain ⟨p,hp,heig⟩ := eigen ha n
  rw [he] at heig
  have he' : mat s n *ᵥ p = ((1+s)^2 * root α n) • p := by
    rw [mat,smul_mulVec,heig,smul_smul,Survival.factor]
    push_cast
    congr 1
    field_simp
  refine (eigen_form (pos_mat hs n) (symmetric s n) p hp he' x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) (root_le_one ha n)) (norm_nn x)

theorem average (a b : ℝ) (x : Config n → ℝ) :
    walk a b n *ᵥ x + walk b a n *ᵥ x = (2:ℝ) • (mat ((a+b)/2) n *ᵥ x) := by
  rw [walk_action,walk_action,forward,forward,add_comm b a,mat,smul_mulVec]
  funext u
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem form (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Config n → ℝ) :
    x ⬝ᵥ walk a b n *ᵥ x ≤ (1+(a+b)/2)^2 * (x ⬝ᵥ x) := by
  have he : x ⬝ᵥ walk b a n *ᵥ x = x ⬝ᵥ walk a b n *ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,reverse_walk,dotProduct_comm]
  have ht := congrArg (fun w => x ⬝ᵥ w) (average a b x)
  simp only [dotProduct_add,he,dotProduct_smul,smul_eq_mul] at ht
  linarith only [ht,diagonal_bound (show 0 ≤ (a+b)/2 by positivity) x]

end
end Theory.KitaevPauli.Ring.TiltedReturns
