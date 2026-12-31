import FractionLocal

/-!
# A size-independent estimate for the negative spectrum
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem before (v : Config n → ℝ) (i : Fin (n+3)) :
    -(10/7:ℝ)*(v ⬝ᵥ v) ≤ state v i + link v (i-1) := by
  let f (w : Config n) := bias (w.1 i)*v w^2 + v w*v (turn (i-1) w)
  let g (w : Config n) := (v w)^2
  have he (w : Config n) : -(10/7:ℝ)*(g w+g (turn (i-1) w)) ≤ f w + f (turn (i-1) w) := by
    simp only [f,g,turn_before,turn_twice]
    exact crossing _ _ _
  have h := Finset.sum_le_sum (s := Finset.univ) fun w _ => he w
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,turn_sum,turn_sum] at h
  have e : ∑ w, f w = state v i + link v (i-1) := by
    simp only [f,Finset.sum_add_distrib,state,link]
  have e' : ∑ w, g w = v ⬝ᵥ v := by simp only [g,pow_two,dotProduct]
  rw [e,e'] at h
  linarith only [h]

def baseRate (s : ℝ) (n : ℕ) := ((n+3:ℕ):ℝ)*(1+s)

def floorRate (s : ℝ) (n : ℕ) := 5/7 * baseRate s n

theorem kernel_floor (hs : 0 ≤ s) (v : Config n → ℝ) :
    -floorRate s n * (v ⬝ᵥ v) ≤ v ⬝ᵥ (kernel s n *ᵥ v) := by
  have h0 := Finset.sum_le_sum (s := Finset.univ) fun i _ => before v i
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => at_site hs v i
  have hl : (∑ i, link v (i-1)) = ∑ i, link v i :=
    Equiv.sum_comp (Equiv.subRight 1) (link v)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,hl] at h0
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at h1
  have e : v ⬝ᵥ (kernel s n *ᵥ v) = ∑ i, contribution s v i := by
    rw [dotProduct]
    simp only [kernel_row,Finset.mul_sum,contribution,piece]
    rw [Finset.sum_comm]
  rw [e,floorRate,baseRate]
  linarith only [mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1+s),h1]

end
end Theory.KitaevPauli.Ring.Fraction
