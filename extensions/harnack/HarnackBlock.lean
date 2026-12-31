import HarnackSignal

/-!
# A bulk estimate from a finite first-bond expectation

A single exponential in the comparison length suffices. The measured
chain can have any number of tail bits at least the comparison length.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Descent

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

theorem first_response (ht : 0 < t) (hu : Good (arm t n) u s) (hs : 0 ≤ s)
    (hi : i ≤ m) :
    response t t s u i ≤ ratio t ^ m * (s * (u ⬝ᵥ (T n *ᵥ u))) / t := by
  have h := (at_distance ht hu 0 i).1
  rw [bit_first,Nat.zero_add] at h
  have e : 0 ≤ u := hu.nonneg
  have l := dotProduct_le_dotProduct_of_nonneg_left h e
  rw [dotProduct_smul,smul_eq_mul] at l
  have h' := pow_le_pow_right₀ (ratio_one ht) hi
  have k := bit_pos e 0
  rw [bit_first] at k
  have v := mul_le_mul_of_nonneg_right h' (dotProduct_nonneg_of_nonneg e k)
  rw [Propagation.response,show field t t i = t by simp [field]]
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [mul_le_mul_of_nonneg_left (l.trans v) hs]

theorem first_bound (ht : 0 < t) (hs : 0 ≤ s) {u : Cube (n+1+m) → ℝ}
    (hu : Good (arm t (n+1+m)) u s) :
    total t m ≤ 1+2*(t+2)*(m+1)*ratio t^m*(s * (u ⬝ᵥ (T (n+1+m) *ᵥ u))) := by
  have e : 0 ≤ u := hu.nonneg
  have k := bit_pos e 0
  rw [bit_first] at k
  have p := mul_nonneg hs (dotProduct_nonneg_of_nonneg e k)
  have l := ratio_pos ht
  have hb := row_expectation (n := n) (m := m) ht ht le_rfl
    (div_nonneg (mul_nonneg (pow_nonneg l.le m) p) ht.le) (fun _ h => first_response ht hu hs h)
  have hc := front_le (n := n) (m := m) ht e
  rw [← homogeneous ht] at hu
  apply (block_bound ht le_rfl hu).trans
  rw [show 1+t-t = 1 by ring,one_pow]
  rw [← mul_div_assoc] at hb
  have eq (z : ℝ) : t*(t+2)*(m+1)*z/t = (t+2)*(m+1)*z := by field_simp
  rw [eq] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hc hs]

theorem finite_bound (ht : 0 < t) (hm : m ≤ n) :
    total t m ≤ 1+2*(t+2)*(m+1)*ratio t^m*deficit t t n := by
  rw [deficit_eq ht ht.le]
  have f (k : ℕ) (he : k = n-m+1+m) {v : Cube k → ℝ} {s : ℝ}
      (hv : Good (arm t k) v s) (hs : 0 ≤ s) :
      total t m ≤ 1+2*(t+2)*(m+1)*ratio t^m*(s * (v ⬝ᵥ (T k *ᵥ v))) := by
    subst k
    exact first_bound ht hs hv
  exact f (n+1) (by omega) (state_arm ht n) (signed_pos ht ht.le n).le

theorem density_bound (ht : 0 < t) (hm : m ≤ n) :
    limit t ≤ (3+2*t)/(m+1) + 2*(t+2)*ratio t^m*deficit t t n := by
  have h := (bounded_error ht m).1.trans (finite_bound ht hm)
  have e : 0 < (m:ℝ)+1 := by positivity
  apply (mul_le_mul_iff_right₀ e).mp
  rw [mul_add,mul_comm _ ((3+2*t)/_),div_mul_cancel₀ _ e.ne']
  linarith only [h]

theorem gap (ht : 0 < t) (hm : m ≤ n)
    (he : 2*(3+2*t) ≤ (m+1)*limit t) :
    limit t / (4*(t+2)*ratio t^m) ≤ deficit t t n := by
  have h := density_bound ht hm
  have l := ratio_pos ht
  have k : (3+2*t)/(m+1) ≤ limit t/2 :=
    (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr (by linarith only [he])
  exact (div_le_iff₀ (by positivity : 0 < 4*(t+2)*ratio t^m)).mpr (by linarith only [h,k])

end
end Theory.KitaevCut.Harnack
