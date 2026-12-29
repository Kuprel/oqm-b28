import Kitaev.Cut.Cubic

/-!
A linear upper bound for the signed charges passes to the limiting
density with coefficient α²/2. The trial vectors may be a finite family.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial
open Matrix Set UnsolvedTargets UnsolvedTargets.Kitaev ManyBitPauli KitaevLimit KitaevBlock KitaevBound
open scoped ComplexOrder
noncomputable section
variable {e α t : ℝ}

private theorem young (ht : 0 < t) (x y : ℝ) :
    (x+y)^2 ≤ (1+t)*x^2 + (1+t⁻¹)*y^2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add t ((1+t)*_), ← mul_assoc t, ← mul_assoc t (1+t⁻¹), mul_add t 1 t⁻¹,
    mul_inv_cancel₀ ht.ne']
  nlinarith [sq_nonneg (t*x-y)]

private theorem nsq_diff {ι : Type} [Fintype ι] (ht : 0 < t) (x y : ι → ℂ) :
    nsq (x-y) ≤ (1+t)*nsq x + (1+t⁻¹)*nsq y := by
  simp only [nsq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (young ht _ _)

private theorem real_three {ι : Type} [Fintype ι] (ht : 0 < t) (u v w : ι → ℝ) :
    (u+v+w) ⬝ᵥ (u+v+w) ≤ (1+t)*(u ⬝ᵥ u) + (1+t⁻¹)*2*(v ⬝ᵥ v + w ⬝ᵥ w) := by
  simp only [dotProduct, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [young ht (u i) (v i+w i),
    mul_le_mul_of_nonneg_left (show (v i+w i)^2 ≤ 2*(v i*v i+w i*w i) by nlinarith [sq_nonneg (v i-w i)])
      (show 0 ≤ 1+t⁻¹ by positivity)]

def slope (α t : ℝ) := (1+t)^2 * α^2/2
def err (α t : ℝ) := ((1+t) * α^2 * 4 + 1)*(1+t⁻¹)/2

theorem line_trial (he : 0 < e) (ha : 0 < α) (hb : α < 1/2)
    (hr : 1-α = α*(1+e)) (ht : 0 < t) (n : ℕ) (u : Cube n → ℝ) :
    lineE α (n+1) * (u ⬝ᵥ u) ≤ slope α t * q (D e n) u + err α t * (u ⬝ᵥ u) := by
  let ψ := cast n u
  have hψ : nsq ψ = 2 * (u ⬝ᵥ u) := nsq_cast n u
  have hA : (A e n *ᵥ u) ⬝ᵥ (A e n *ᵥ u) ≤
      (1+t)*q (D e n) u + (1+t⁻¹)*4*(u ⬝ᵥ u) := by
    rw [A, add_mulVec, add_mulVec]
    refine (real_three ht _ _ _).trans ?_
    rw [unit_image (site he n).tsym (site he n).tsq, unit_image (L_symm n) (L_sq n), q]
    exact le_of_eq (by ring)
  have hB : nsq (block n α *ᵥ ψ) ≤
      2 * α^2 * ((1+t)*q (D e n) u + (1+t⁻¹)*4*(u ⬝ᵥ u)) := by
    rw [block_link hr, nsq_smul, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      pow_two (sgn n), sgn_sq, one_mul]
    linarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg α)]
  have hL : nsq ((1-α) • (b (Fin.last n) *ᵥ ψ)) ≤ 2 * (u ⬝ᵥ u) := by
    have e1 : nsq (b (Fin.last n) *ᵥ ψ) = 2 * (u ⬝ᵥ u) := by
      have := nsq_mulVec (b_herm (Fin.last n)) ψ
      rw [b_sq, one_mulVec, nsq_star] at this
      exact (Complex.ofReal_injective this.symm).trans hψ
    have e2 : (1-α) • (b (Fin.last n) *ᵥ ψ) = ((1-α : ℝ) : ℂ) • (b (Fin.last n) *ᵥ ψ) := by
      rw [Complex.coe_smul]
    rw [e2, nsq_smul, e1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (dot_self_nonneg u)) (by nlinarith)
  have hQ : nsq (lineQ (n+1) α *ᵥ ψ) ≤
      (1+t)*(2 * α^2 * ((1+t)*q (D e n) u + (1+t⁻¹)*4*(u ⬝ᵥ u))) +
      (1+t⁻¹)*(2 * (u ⬝ᵥ u)) := by
    have e1 : lineQ (n+1) α = block n α - (1-α) • b (Fin.last n) := by rw [block, add_sub_cancel_right]
    rw [e1, sub_mulVec, smul_mulVec]
    exact (nsq_diff ht _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
      (mul_le_mul_of_nonneg_left hL (by positivity)))
  obtain ⟨hp, -⟩ := line_bottom α (n+1)
  have key := hp.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star, energy, smul_mulVec,
    dotProduct_smul, nsq_mulVec (line_herm α), hψ, smul_eq_mul, smul_eq_mul] at key
  have key' : (0:ℝ) ≤ 1/2 * nsq (lineQ (n+1) α *ᵥ ψ) - lineE α (n+1) * (2 * (u ⬝ᵥ u)) := by
    simpa using (Complex.le_def.mp key).1
  unfold slope err
  linarith only [key', hQ]

/-- Uniform upper bounds up to an additive constant suffice. -/
theorem of_ensembles (he : 0 < e) (ha : 0 < α) (hb : α < 1/2) (hr : 1-α = α*(1+e))
    {c δ : ℝ} (h : ∀ n : ℕ, 2 ≤ n → ∃ (ι : Type) (_ : Fintype ι) (v : ι → Cube n → ℝ),
      ∑ i, v i ⬝ᵥ v i = 1 ∧ ∑ i, q (D e n) (v i) ≤ c + δ*n) :
    densityE α ≤ α^2/2*δ := by
  have bound (t : ℝ) (ht : 0 < t) : densityE α ≤ slope α t * δ := by
    by_contra! bad
    obtain ⟨m,hm⟩ := exists_nat_gt ((slope α t*c + err α t + 9/2)/(densityE α - slope α t*δ))
    let n := m+2
    obtain ⟨ι,i,v,hv,hu⟩ := h n (by omega)
    have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => line_trial he ha hb hr ht n (v j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hv] at sum
    have lo := (abs_le.mp (line_error ⟨ha.le,hb.le⟩ (show n+1 ≠ 0 by omega))).1
    have val := (div_lt_iff₀ (sub_pos.mpr bad)).mp hm
    have coeff : 0 ≤ slope α t := by unfold slope; positivity
    have gt : (m:ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    push_cast at lo
    linarith only [sum, lo, density_nonneg ⟨ha.le,hb.le⟩, mul_le_mul_of_nonneg_left hu coeff,
      val, mul_le_mul_of_nonneg_right gt (sub_pos.mpr bad).le]
  have cont : Continuous fun t : ℝ => slope α t * δ := by unfold slope; fun_prop
  have le : densityE α ≤ slope α 0 * δ :=
    ge_of_tendsto (cont.continuousWithinAt (s := Ioi 0) (x := 0))
      (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun _ hx => bound _ hx)
  simpa [slope] using le

end
end Theory.KitaevCut.Trial
