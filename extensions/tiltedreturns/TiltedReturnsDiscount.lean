import TiltedReturnsRadius

/-! A discount that costs a factor of at most two over the entire time window. -/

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

def scaleAt (a b : ℝ) := (1+a)*(1+b)
def damp (k : ℕ) : ℝ := 1-1/(2*(k:ℝ))
def disc (k : ℕ) (a b : ℝ) := damp k / scaleAt a b

theorem scale_one (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ scaleAt a b := by
  rw [scaleAt]
  nlinarith

theorem damp_nn (hk : 0 < k) : 0 ≤ damp k := by
  rw [damp,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]

theorem damp_le (k : ℕ) : damp k ≤ 1 := by
  rw [damp]
  exact sub_le_self _ (by positivity)

theorem damp_cost (hk : 0 < k) (hm : m ≤ k) : 1/2 ≤ damp k ^ m := by
  have h := damp_nn hk
  apply le_trans _ (pow_le_pow_of_le_one h (damp_le k) hm)
  unfold damp at *
  have hp := one_add_mul_le_pow (a:=-(1/(2*(k:ℝ)))) (by linarith) k
  rw [← sub_eq_add_neg] at hp
  refine le_trans ?_ hp
  field_simp
  linarith

theorem disc_nn (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ disc k a b :=
  div_nonneg (damp_nn hk) (zero_le_one.trans (scale_one ha hb))

theorem disc_le (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : disc k a b ≤ 1 := by
  have h := scale_one ha hb
  rw [disc,div_le_iff₀ (by linarith),one_mul]
  exact (damp_le _).trans h

theorem disc_gap (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : k*(a-b)^2 ≤ 1) :
    disc k a b * (1+(a+b)/2)^2 ≤ 1-1/(4*(k:ℝ)) := by
  have hs := scale_one ha hb
  rw [disc,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  have hx : damp k * ((a-b)^2/4) ≤ (a-b)^2/4 :=
    mul_le_of_le_one_left (by positivity) (damp_le _)
  have ht : (a-b)^2/4 ≤ 1/(4*(k:ℝ))*scaleAt a b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hs,he]
  calc
    _ = damp k * scaleAt a b + damp k * ((a-b)^2/4) := by rw [scaleAt];ring
    _ ≤ damp k * scaleAt a b + 1/(4*(k:ℝ))*scaleAt a b := by linarith only [hx,ht]
    _ = _ := by rw [damp];ring

theorem gap_form (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : k*(a-b)^2 ≤ 1)
    (x : Config n → ℝ) :
    x ⬝ᵥ (disc k a b • walk a b n) *ᵥ x ≤ (1-1/(4*(k:ℝ))) * (x ⬝ᵥ x) := by
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (form ha hb x) (disc_nn hk ha hb)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (disc_gap hk ha hb he) (norm_nn _))

end
end Theory.KitaevPauli.Ring.TiltedReturns
