import ZoomWeight

/-!
# The sign test restricted to the central exponents
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Real Polynomial

def fee (n k : ℕ) (a h t : ℝ) :=
  exp (-a*h)^(2*k) * put (t * exp h) (straight n k)

theorem left_fee (n k : ℕ) (a h t : ℝ) :
    (t*exp h) * fee n k a h t =
      ∑ i ∈ range (2*k+2), toll (2*k) i a h t (leftCount n k i) := by
  have hm := map_mul (put (t*exp h)) Polynomial.X (straight n k)
  rw [put_X] at hm
  rw [fee,mul_left_comm,← hm]
  change exp (-a*h)^(2*k) * eval₂ (Nat.castRingHom ℝ) (t*exp h) (Polynomial.X * straight n k) = _
  rw [eval₂_eq_sum_range' _ (Hinge.degree n k),Finset.mul_sum]
  simp only [toll,leftCount,Nat.coe_castRingHom]

theorem right_fee (n k : ℕ) (b h r : ℝ) :
    fee n k b h r =
      ∑ i ∈ range (2*k+2), toll (2*k) i b h r ((straight n k).coeff i) := by
  change exp (-b*h)^(2*k) * eval₂ (Nat.castRingHom ℝ) (r*exp h) (straight n k) = _
  rw [eval₂_eq_sum_range' _ (show (straight n k).natDegree < 2*k+2 from
    (straight_degree n k).trans_lt (by omega)),Finset.mul_sum]
  simp only [toll,Nat.coe_castRingHom]

variable {u v : ℝ}

theorem band_order (ht : 0 < t) (hr : t < r) (hu : u < 0) (hv : 0 < v)
    (h : Cut n k m a b) :
    r^m * (signal t (vector t n k) - (t*exp u) * fee n k a u t) ≤
      t^m * (signal r (vector r n k) + fee n k b v r) := by
  rw [signal_sum,signal_sum,left_fee,right_fee,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hi₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he := monomial (m:=m) (i:=i) (k:=2*k) (a:=a) (b:=b) (s:=balance n k i)
    ht hr hu hv (Nat.cast_nonneg (leftCount n k i)) (Nat.cast_nonneg (rightCount n k i))
    rfl (fun hh => h.1 i hh hi₀) (fun hh => h.2 i hh hi₀)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (pow_pos ht m).le
  apply add_le_add_right
  have hr₀ := ht.trans hr
  unfold toll
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_straight n k i)) (by positivity))
    (by positivity)

theorem detect (ht : 0 < t) (hr : t < r) (hu : u < 0) (hv : 0 < v)
    (ha : 0 < signal t (vector t n k) - (t*exp u) * fee n k a u t)
    (hb : signal r (vector r n k) + fee n k b v r < 0) : Clash n k a b := by
  by_contra he
  obtain ⟨m,hm⟩ := cut he
  exact (mul_neg_of_pos_of_neg (pow_pos ht m) hb).not_ge
    ((mul_pos (pow_pos (ht.trans hr) m) ha).le.trans (band_order ht hr hu hv hm))

end
end Theory.KitaevCut.Zoom
