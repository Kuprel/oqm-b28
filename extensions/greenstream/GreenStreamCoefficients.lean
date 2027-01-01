import GreenStreamTest

/-!
# Computing all threshold coefficients from the final column sums
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenStream
open UnsolvedTargets Single GreenRows GreenPower GreenHalf
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

variable {d : ℕ} {q r : ℕ → ℝ}

def weight (n k j : ℕ) : ℝ := 2^k * count n^(2*k-j) * ((2*k).choose j : ℝ)

def coef (n k d : ℕ) (q r : ℕ → ℝ) (l : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (2*k+1),
    if i+j = l then r i * weight n k j else 0) -
  (if l ≤ d then count n^k * q l else 0)

theorem weight_sum (n k : ℕ) (y : ℝ) :
    ∑ j ∈ Finset.range (2*k+1), weight n k j * y^j = (2*(count n+y)^2)^k := by
  rw [mul_pow,← pow_mul,add_comm (count n),add_pow,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by unfold weight;ring)

theorem convolution (n k d : ℕ) (r : ℕ → ℝ) (y : ℝ) :
    (∑ l ∈ Finset.range (d+2*k+1), (∑ i ∈ Finset.range (d+1),
      ∑ j ∈ Finset.range (2*k+1), if i+j = l then r i * weight n k j else 0)*y^l) =
    (2*(count n+y)^2)^k * Green.poly d r y := by
  rw [mul_comm _ (Green.poly d r y),← weight_sum,Green.poly]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ha := Finset.mem_range.mp hi
  have hb := Finset.mem_range.mp hj
  have hm : i+j ∈ Finset.range (d+2*k+1) := Finset.mem_range.mpr (by omega)
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,hm,ite_true,pow_add]
  ring

theorem coefficients (n k d : ℕ) (q r : ℕ → ℝ) (y : ℝ) :
    GreenHalf.compare n k (Green.poly d q) (Green.poly d r) y =
      Green.poly (d+2*k) (coef n k d q r) y := by
  rw [GreenHalf.compare,← convolution]
  conv_rhs => rw [Green.poly]
  simp only [coef,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [Green.poly,Finset.mul_sum]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
  · intro i hi
    have hi := Finset.mem_sdiff.mp hi
    simp only [Finset.mem_range] at hi
    simp [show ¬ i ≤ d by omega]
  intro i hi
  rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_assoc]

end
end Theory.KitaevPauli.Ring.GreenStream
