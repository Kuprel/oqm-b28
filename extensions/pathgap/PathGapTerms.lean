import PathGapPeak

/-!
# The centre and weight of each possible number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def steps (n : ℕ) := (n+3)^2
def trials (n : ℕ) := 2 * steps n
def fraction (n j : ℕ) : ℝ := (j:ℝ) / trials n
def center (n j : ℕ) : ℝ := (1 - fraction n j)/2

def term (n j : ℕ) (α : ℝ) : ℝ :=
  ((count n (steps n) j:ℝ) / ((n+3:ℕ):ℝ)^(steps n)) *
    profile j (trials n-j) (1-2*α)

theorem trials_pos (n : ℕ) : 0 < trials n := by unfold trials steps; positivity

theorem trials_ge (hj : j ≤ steps n) : j ≤ trials n := by unfold trials; omega

theorem fraction_mem (hj : j ≤ steps n) : fraction n j ∈ Icc (0:ℝ) (1/2) := by
  unfold fraction
  have ht : (0:ℝ) < trials n := by exact_mod_cast trials_pos n
  refine ⟨by positivity, (div_le_iff₀ ht).mpr ?_⟩
  have h : (j:ℝ) ≤ steps n := by exact_mod_cast hj
  rw [trials]
  push_cast
  linarith

theorem center_mem (hj : j ≤ steps n) : center n j ∈ Icc (1/4:ℝ) (1/2) := by
  obtain ⟨hl,hr⟩ := fraction_mem hj
  unfold center
  constructor <;> linarith

theorem center_interior (hj : j ≤ steps n) (hp : j ≠ 0) :
    center n j ∈ Ioo (0:ℝ) (1/2) := by
  have h : 0 < fraction n j := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hp)
    (by exact_mod_cast trials_pos n)
  constructor
  · linarith [(center_mem hj).1]
  unfold center
  linarith

theorem center_zero (n : ℕ) : center n 0 = 1/2 := by simp [center,fraction]

theorem term_nonneg (ha : α ∈ Icc (0:ℝ) (1/2)) (n j : ℕ) : 0 ≤ term n j α := by
  exact mul_nonneg (by positivity) (profile_nonneg _ _
    ⟨by linarith [ha.2],by linarith [ha.1]⟩)

theorem change_variable (ha : 0 < α) (hj : j ≤ m) :
    parameter α ^ j / (1+parameter α)^m = profile j (m-j) (1-2*α) := by
  have he : 1+parameter α = 1 / (2*α) := by unfold parameter; field_simp; ring
  rw [he,parameter,div_pow,div_pow,one_pow,one_div,div_inv_eq_mul,profile,sub_sub_cancel]
  conv_lhs => rw [show m = j+(m-j) by omega,pow_add]
  have hn : (2*α)^j ≠ 0 := by positivity
  field_simp

theorem poly_length (n k : ℕ) : (realPoly n k).natDegree < k+1 := by
  apply Nat.lt_succ_of_le
  apply Polynomial.natDegree_map_le.trans
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => table_degree n k x

theorem mass_sum (ha : 0 < α) (n : ℕ) :
    mass α n (steps n) = ∑ j ∈ Finset.range (steps n+1), term n j α := by
  rw [normalized,Polynomial.eval_eq_sum_range' (poly_length _ _),Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold term
  rw [← change_variable ha (trials_ge hl)]
  have hc : (realPoly n (steps n)).coeff j = (count n (steps n) j : ℝ) :=
    Polynomial.coeff_map (Nat.castRingHom ℝ) j
  rw [hc,trials]
  ring

theorem term_le_mass (ha : α ∈ Ioc (0:ℝ) (1/2)) (hj : j ≤ steps n) :
    term n j α ≤ mass α n (steps n) := by
  rw [mass_sum ha.1]
  exact Finset.single_le_sum (fun i _ => term_nonneg (Ioc_subset_Icc_self ha) n i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem term_peak (ha : α ∈ Icc (0:ℝ) (1/2)) (hj : j ≤ steps n) :
    term n j α * exp (16*((n+3:ℕ):ℝ)^2 * (α-center n j)^2) ≤ term n j (center n j) := by
  have ht : (0:ℝ) < trials n := by exact_mod_cast trials_pos n
  have he : (j:ℝ) + ↑(trials n-j) = (trials n:ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (trials_ge hj)
  have hf : ((j:ℝ)+↑(trials n-j))*fraction n j = j := by
    rw [he,fraction,mul_div_cancel₀ _ ht.ne']
  have hw := fraction_mem hj
  have h := peak hf ⟨hw.1,by linarith [hw.2]⟩
    (show 1-2*α ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.2],by linarith [ha.1]⟩)
  rw [he] at h
  have h1 : 1-2*center n j = fraction n j := by unfold center; ring
  have h2 : 16*((n+3:ℕ):ℝ)^2 * (α-center n j)^2 =
      2*(trials n:ℝ)*(1-2*α-fraction n j)^2 := by
    unfold center trials steps
    push_cast
    ring
  rw [h2,term,term,h1,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end Theory.KitaevPauli.Ring.PathGap
