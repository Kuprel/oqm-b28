import DuoSum

/-!
# Partial derivatives and the covariance of the two counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def leftD (n k : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    (entry n k i j : ℝ) * y^j * (i*x^(i-1))

def rightD (n k : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    (entry n k i j : ℝ) * (j*y^(j-1)) * x^i

def bothD (n k : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    (entry n k i j : ℝ) * (j*y^(j-1)) * (i*x^(i-1))

theorem left_deriv (n k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => sumFree t y n k) (leftD n k x y) x := by
  simp only [free_sum,weight,leftD]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_pow i x).const_mul _

theorem right_deriv (n k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => sumFree x t n k) (rightD n k x y) y := by
  simp only [free_sum,weight,rightD]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((hasDerivAt_pow j y).const_mul _).mul_const _

theorem both_deriv (n k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => leftD n k x t) (bothD n k x y) y := by
  unfold leftD bothD
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((hasDerivAt_pow j y).const_mul _).mul_const _

def mean (n k : ℕ) (f : ℕ → ℕ → ℝ) (x y : ℝ) := average n k f x y / sumFree x y n k

def covariance (n k : ℕ) (x y : ℝ) :=
  mean n k (fun i j => i*(j:ℝ)) x y -
    mean n k (fun i _ => i) x y * mean n k (fun _ j => j) x y

def mixed (n k : ℕ) (x y : ℝ) :=
  (bothD n k x y * sumFree x y n k - leftD n k x y * rightD n k x y) /
    (sumFree x y n k)^2

theorem marked_power (i : ℕ) (x : ℝ) : i*x^i = x*((i:ℝ)*x^(i-1)) := by
  obtain _|i := i
  · simp
  rw [Nat.succ_sub_one,pow_succ]
  ring

theorem first_average (n k : ℕ) (x y : ℝ) :
    average n k (fun i _ => i) x y = x*leftD n k x y := by
  simp only [average,leftD,weight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((entry n k i j:ℝ)*y^j)*marked_power i x

theorem second_average (n k : ℕ) (x y : ℝ) :
    average n k (fun _ j => j) x y = y*rightD n k x y := by
  simp only [average,rightD,weight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((entry n k i j:ℝ)*x^i)*marked_power j y

theorem joint_average (n k : ℕ) (x y : ℝ) :
    average n k (fun i j => i*(j:ℝ)) x y = x*y*bothD n k x y := by
  simp only [average,bothD,weight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((entry n k i j:ℝ)*j*y^j)*marked_power i x +
    ((entry n k i j:ℝ)*x*(i*x^(i-1)))*marked_power j y

theorem mixed_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    covariance n k x y = x*y*mixed n k x y := by
  have h := (free_pos hx hy n k).ne'
  rw [covariance,mean,mean,mean,first_average,second_average,joint_average,mixed]
  field_simp

end
end Theory.KitaevPauli.Ring.Duo
