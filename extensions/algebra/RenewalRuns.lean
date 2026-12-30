import RenewalBound

/-!
# Stripping zeros at one end

The two tails are defined by infinite sums of coefficients. A geometric
bound on the Euclidean norms implies summability of both series of norms.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset Filter Topology
noncomputable section

def front (k : ℕ) (f : Series) : Series := fun w => f (List.replicate k false ++ w)
def back (k : ℕ) (f : Series) : Series := fun w => f (w ++ List.replicate k false)
def run (op : ℕ → Series → Series) (f : Series) : Series := fun w => ∑' k, op k f w
def fromRight (i : Bool) (f : Series) : Series := fun w => f (w ++ [i])

variable (n : ℕ) (f : Series)

theorem size_smul (a : ℝ) : size n (a • f) = |a| * size n f := by
  have hm : mass n (a • f) = a^2 * mass n f := by
    simp only [mass, layer, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [size, hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem coeff_bound (w : Word) : |f w| ≤ size w.length f := by
  induction w generalizing f with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons]
    apply le_trans (ih (tailAt i f))
    apply Real.sqrt_le_sqrt
    rw [mass_succ]
    cases i
    · exact le_add_of_nonneg_right (mass_nonneg ..)
    · exact le_add_of_nonneg_left (mass_nonneg ..)

theorem mass_last : mass (n+1) f = mass n (fromRight false f) + mass n (fromRight true f) := by
  induction n generalizing f with
  | zero => rw [mass_succ, mass_zero, mass_zero, mass_zero, mass_zero]; rfl
  | succ n ih =>
    rw [mass_succ, ih, ih, mass_succ n, mass_succ n]
    have he (b i : Bool) : fromRight b (tailAt i f) = tailAt i (fromRight b f) := rfl
    simp only [he]
    abel

theorem size_front (k : ℕ) : size n (front k f) ≤ size (n+k) f := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    have h : front (k+1) f = front k (tailAt false f) := by
      funext w; simp [front, List.replicate_succ, tailAt]
    rw [h, Nat.add_succ]
    refine (ih _).trans (Real.sqrt_le_sqrt ?_)
    rw [mass_succ]
    exact le_add_of_nonneg_right (mass_nonneg ..)

theorem size_back (k : ℕ) : size n (back k f) ≤ size (n+k) f := by
  induction k generalizing f with
  | zero => rw [show back 0 f = f by funext w; simp [back]]; exact le_rfl
  | succ k ih =>
    have h : back (k+1) f = back k (fromRight false f) := by
      funext w; rw [back, List.replicate_succ', ← List.append_assoc]; rfl
    rw [h, Nat.add_succ]
    refine (ih _).trans (Real.sqrt_le_sqrt ?_)
    rw [mass_last]
    exact le_add_of_nonneg_right (mass_nonneg ..)

def Decays (f : Series) : Prop :=
  ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧ ∀ n, size n f ≤ K*q^n

theorem Decays.summed {f : Series} (hf : Decays f) : Summed f := by
  obtain ⟨q,K,hq,hu,_,h⟩ := hf
  exact Summable.of_nonneg_of_le (fun n => size_nonneg n f) h
    ((summable_geometric_of_lt_one hq hu).mul_left K)

theorem run_summable {f : Series} (hf : Decays f) {op : ℕ → Series → Series}
    (h : ∀ k n, size n (op k f) ≤ size (n+k) f) (w : Word) :
    Summable (fun k => op k f w) := by
  obtain ⟨q,K,hq,hu,_,hs⟩ := hf
  apply Summable.of_norm_bounded (g := fun k => K*q^w.length*q^k)
    ((summable_geometric_of_lt_one hq hu).mul_left _)
  intro k
  rw [Real.norm_eq_abs, mul_assoc, ← pow_add]
  exact (coeff_bound _ _).trans ((h k _).trans (hs _))

theorem run_decay {f : Series} (hf : Decays f) {op : ℕ → Series → Series}
    (h : ∀ k n, size n (op k f) ≤ size (n+k) f) : Decays (run op f) := by
  have lim : Tendsto (fun m => ∑ k ∈ range m, op k f) atTop (𝓝 (run op f)) := by
    rw [tendsto_pi_nhds]
    intro w
    simp only [Finset.sum_apply, run]
    exact (run_summable hf h w).hasSum.tendsto_sum_nat
  obtain ⟨q,K,hq,hu,hK,hs⟩ := hf
  have ha := summable_geometric_of_lt_one hq hu
  refine ⟨q, K*(∑' k : ℕ, q^k), hq, hu, mul_nonneg hK
    (tsum_nonneg (fun k => pow_nonneg hq k)), ?_⟩
  intro n
  have cont : Continuous (fun z : Series => size n z) := by
    unfold size mass layer
    fun_prop
  apply le_of_tendsto (cont.continuousAt.tendsto.comp lim)
  refine Filter.Eventually.of_forall fun m => ?_
  rw [Function.comp_apply, mul_right_comm K]
  refine (size_sum ..).trans ?_
  have hh := ha.sum_le_tsum (range m) (fun i _ => pow_nonneg hq i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg hK (pow_nonneg hq n)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_assoc, ← pow_add]
  exact (h k n).trans (hs _)

end
end Theory.KitaevCut.Renewal
