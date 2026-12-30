import LocusScale

/-!
# The normalized vacuum return as a binomial average
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


open InverseMoment

def average (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (size n+1), profile n (n*n) i * weight (size n) i x

theorem profile_bounds (n m i : ℕ) : profile n m i ∈ Icc (0:ℝ) 1 := by
  rcases le_or_gt i (2*m) with h|h
  · exact Ioc_subset_Icc_self (range_profile n m i h)
  simp [profile_end n m i h]

theorem parameter_weight (ht : 0 < t) (hi : i ≤ size n) :
    weight (size n) i (parameter t) =
      ((reference n (n*n)).coeff i:ℝ) * t^i / mass t n^(2*(n*n)) := by
  have h : 1-parameter t = 3/(3+t) := by
    unfold parameter
    field_simp
    ring
  rw [weight,h,parameter,binomial,mass,mul_pow,← pow_mul,show 2*(2*(n*n)) = size n by
    simp only [size]; ring]
  push_cast
  change (_:ℝ)*_*(3/(3+t))^(size n-i) = (_:ℝ) * (3^(size n-i)*((size n).choose i:ℝ)) *
    t^i / _
  rw [div_pow,div_pow]
  have hp : (3+t)^size n = (3+t)^i*(3+t)^(size n-i) := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [hp]
  field_simp

theorem term (ht : 0 < t) (hi : i ≤ size n) :
    profile n (n*n) i * weight (size n) i (parameter t) =
      ((returns n (n*n)).coeff i:ℝ) * t^i / mass t n^(2*(n*n)) := by
  have h := reference_pos n (n*n) i hi
  rw [profile,parameter_weight ht hi]
  field_simp

theorem average_eq (ht : 0 < t) (n : ℕ) :
    average n (parameter t) = Return.count t n (n*n) / mass t n^(2*(n*n)) := by
  have hd : (returns n (n*n)).natDegree < size n+1 :=
    Nat.lt_succ_of_le ((degree_returns n _).trans (by unfold size; omega))
  rw [average,← eval_returns]
  change _ = Polynomial.eval₂ (Int.castRingHom ℝ) t (returns n (n*n)) / _
  rw [Polynomial.eval₂_eq_sum_range' _ hd,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  exact term ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem term_le_average (hx : x ∈ Icc (0:ℝ) 1) (hi : i ≤ size n) :
    profile n (n*n) i * weight (size n) i x ≤ average n x := by
  apply Finset.single_le_sum (f := fun j => profile n (n*n) j * weight (size n) j x)
    _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact fun j _ => mul_nonneg (profile_bounds _ _ _).1 (weight_nonneg hx _ _)

end
end Theory.KitaevCut.Locus
