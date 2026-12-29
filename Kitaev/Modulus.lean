import Kitaev.Cut.Link

/-!
# A two-coupling bound for the energy density

After rescaling the supercharge by the coupling, only the sum of the linear
Majoranas varies. Its square is the number of sites times the identity.
This gives an exact Lipschitz bound for the rescaled square root of the
density in the reciprocal coupling, including a quadratic bound at any zero.
-/

set_option autoImplicit false
namespace Theory.KitaevLimit
open Matrix Filter Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevCut
open scoped ComplexOrder Real Topology

private theorem charge_compare (N : ℕ) [NeZero N] (α β : ℝ) :
    (β : ℂ) • charge N α = (α : ℂ) • charge N β + ((β-α : ℝ) : ℂ) • bsum N := by
  unfold charge bsum
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  module

private theorem sqrt_nsq_add {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    √(nsq (x+y)) ≤ √(nsq x) + √(nsq y) := by
  have t := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)
  rw [← WithLp.toLp_add, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2] at t
  exact t

private theorem sqrt_nsq_smul {ι : Type} [Fintype ι] (c : ℝ) (x : ι → ℂ) :
    √(nsq ((c : ℂ) • x)) = |c| * √(nsq x) := by
  rw [nsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs]

private theorem bsum_norm {N : ℕ} (x : Bits N → ℂ) :
    nsq (bsum N *ᵥ x) = N * nsq x := by
  have h := nsq_mulVec bsum_herm x
  rw [bsum_sq, smul_mulVec, one_mulVec, dotProduct_smul, nsq_star, smul_eq_mul] at h
  exact_mod_cast h.symm

private theorem charge_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Mat ι} {E : ℝ} (h : Qᴴ = Q) (he : Bottom (energy Q) E) (v : ι → ℂ) :
    2 * E * nsq v ≤ nsq (Q *ᵥ v) := by
  have key := he.1.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec h, smul_eq_mul, smul_eq_mul] at key
  have h' : (0:ℝ) ≤ 1/2 * nsq (Q *ᵥ v) - E * nsq v := by
    simpa using (Complex.le_def.mp key).1
  linarith only [h']

private theorem charge_attained {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Mat ι} {E : ℝ} (h : Qᴴ = Q) (he : Bottom (energy Q) E) :
    ∃ v, 0 < nsq v ∧ nsq (Q *ᵥ v) = 2 * E * nsq v := by
  obtain ⟨_, v, hv, eig⟩ := he
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  · have eq := congrArg (fun w => star v ⬝ᵥ w) eig
    rw [energy, smul_mulVec, dotProduct_smul, nsq_mulVec h, dotProduct_smul, nsq_star,
      smul_eq_mul, smul_eq_mul] at eq
    apply Complex.ofReal_inj.mp
    push_cast
    linear_combination 2 * eq

private theorem ring_sqrt_le {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (n : ℕ) :
    β * √(2 * ringE α n) ≤ α * √(2 * ringE β n) + |β-α| * √((n+3 : ℕ) : ℝ) := by
  have qa := charge_herm (L := n+3) (by omega) α
  have qb := charge_herm (L := n+3) (by omega) β
  obtain ⟨v, hv, eq⟩ := charge_attained qb (ring_bottom β n)
  have c := congrArg (fun Q => Q *ᵥ v) (charge_compare (n+3) α β)
  rw [smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec] at c
  have hi := sqrt_nsq_add ((α : ℂ) • (charge (n+3) β *ᵥ v))
    (((β-α : ℝ) : ℂ) • (bsum (n+3) *ᵥ v))
  rw [← c, sqrt_nsq_smul, sqrt_nsq_smul, sqrt_nsq_smul, abs_of_nonneg hb, abs_of_nonneg ha,
    eq, bsum_norm, Real.sqrt_mul' _ hv.le, Real.sqrt_mul' _ hv.le] at hi
  have lo := Real.sqrt_le_sqrt (charge_lower qa (ring_bottom α n) v)
  rw [Real.sqrt_mul' _ hv.le] at lo
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hv)).mp
  rw [add_mul, mul_assoc, mul_assoc α, mul_assoc |β-α|]
  exact (mul_le_mul_of_nonneg_left lo hb).trans hi

variable {α β : ℝ}

private theorem density_sqrt_le (ha : α ∈ Icc 0 (1/2 : ℝ)) (hb : β ∈ Icc 0 (1/2 : ℝ)) :
    β * √(2 * densityE α) ≤ α * √(2 * densityE β) + |β-α| := by
  have lim {x : ℝ} (hx : x ∈ Icc 0 (1/2 : ℝ)) :
      Tendsto (fun n => √(2 * (ringE x n / ((n+3 : ℕ) : ℝ)))) atTop (𝓝 √(2 * densityE x)) :=
    ((ring_limit hx).const_mul 2).sqrt
  refine le_of_tendsto_of_tendsto' ((lim ha).const_mul β)
    (((lim hb).const_mul α).add_const |β-α|) fun n => ?_
  have hn : 0 < ((n+3 : ℕ) : ℝ) := by positivity
  simp only [← mul_div_assoc, Real.sqrt_div' _ hn.le]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn),
    add_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn).ne']
  exact ring_sqrt_le ha.1 hb.1 n

/-- A comparison at two couplings, valid even at a degeneracy. -/
theorem density_sqrt_compare (ha : α ∈ Icc 0 (1/2 : ℝ)) (hb : β ∈ Icc 0 (1/2 : ℝ)) :
    |β * √(2 * densityE α) - α * √(2 * densityE β)| ≤ |β-α| := by
  have h := density_sqrt_le hb ha
  rw [abs_sub_comm α β] at h
  exact abs_sub_le_iff.mpr ⟨by linarith only [density_sqrt_le ha hb], by linarith only [h]⟩

/-- As a function of the reciprocal coupling, the rescaled square root
of the density is 1-Lipschitz. -/
theorem density_reciprocal (ha : α ∈ Ioc 0 (1/2 : ℝ)) (hb : β ∈ Ioc 0 (1/2 : ℝ)) :
    |√(2 * densityE α)/α - √(2 * densityE β)/β| ≤ |1/α - 1/β| := by
  rw [div_sub_div _ _ ha.1.ne' hb.1.ne', div_sub_div _ _ ha.1.ne' hb.1.ne',
    one_mul, mul_one, abs_div, abs_div, mul_comm _ β]
  exact div_le_div_of_nonneg_right (density_sqrt_compare ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩)
    (abs_nonneg _)

/-- The energy density grows at most quadratically away from any zero. -/
theorem density_at_zero (ha : α ∈ Icc 0 (1/2 : ℝ)) (hb : β ∈ Icc 0 (1/2 : ℝ))
    (hz : densityE β = 0) : 2 * β^2 * densityE α ≤ (β-α)^2 := by
  have h := density_sqrt_le ha hb
  rw [hz, mul_zero, Real.sqrt_zero, mul_zero, zero_add] at h
  have hs := pow_le_pow_left₀ (mul_nonneg hb.1 (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (density_nonneg ha)), sq_abs] at hs
  linarith only [hs]

/-- Between two zeros, add the two one-sided bounds to eliminate the
intermediate coupling. Equality in both requires the harmonic mean. -/
theorem density_between_zeros {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/2)
    (hx : α ∈ Icc a b) (za : densityE a = 0) (zb : densityE b = 0) :
    (a+b) * √(2 * densityE α) ≤ b-a := by
  have hα : α ∈ Icc 0 (1/2 : ℝ) := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have l := density_sqrt_le hα ⟨ha, hx.1.trans hα.2⟩
  have r := density_sqrt_le hα ⟨hα.1.trans hx.2, hb⟩
  rw [za, mul_zero, Real.sqrt_zero, mul_zero, zero_add, abs_of_nonpos (sub_nonpos.mpr hx.1)] at l
  rw [zb, mul_zero, Real.sqrt_zero, mul_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr hx.2)] at r
  linarith only [l, r]

/-- One sample in each of finitely many successive intervals with zero
endpoints. The total of their square roots is controlled by the full width,
independently of the number of intervals. -/
theorem density_sum_between_zeros (z x : ℕ → ℝ) (n : ℕ) (h : Monotone z)
    (lo : 0 ≤ z 0) (hi : z n ≤ 1/2) (hz : ∀ i ≤ n, densityE (z i) = 0)
    (hx : ∀ i < n, x i ∈ Icc (z i) (z (i+1))) :
    2 * z 0 * (∑ i ∈ Finset.range n, √(2 * densityE (x i))) ≤ z n - z 0 := by
  rw [Finset.mul_sum, ← Finset.sum_range_sub z n]
  refine Finset.sum_le_sum fun i hi' => ?_
  have hin := Finset.mem_range.mp hi'
  have li := h (Nat.zero_le i)
  have ri := h (Nat.le_succ i)
  apply le_trans _ (density_between_zeros (lo.trans li) ((h hin).trans hi)
    (hx i hin) (hz i hin.le) (hz (i+1) hin))
  exact mul_le_mul_of_nonneg_right (by linarith only [li, ri]) (Real.sqrt_nonneg _)

/-- Numerical ceiling for any return to positive density inside the
certified bracket. The upper endpoint is itself a zero. -/
theorem density_return {p : ℝ} (hp : 0.4601 < p) (zp : densityE p = 0)
    (zu : densityE (500/1031) = 0) (hx : α ∈ Icc p (500/1031 : ℝ)) :
    densityE α < 0.000346147 := by
  have h := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) hx zp zu
  have hs := Real.sqrt_nonneg (2 * densityE α)
  have ht : √(2 * densityE α) < 0.02631145 := by
    linarith only [h, hp, mul_nonneg (sub_nonneg.mpr hp.le) hs]
  have he := density_nonneg (α := α) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have sq := pow_le_pow_left₀ hs ht.le 2
  rw [Real.sq_sqrt (by positivity)] at sq
  linarith only [sq]

/-- A universal upper bound from the solvable endpoint. -/
theorem density_upper (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    densityE α ≤ (1-2*α)^2/2 := by
  linarith only [density_at_zero ha ⟨by norm_num, le_rfl⟩ density_half]

/-- Convert the stored lower margin into an explicit separation from every zero. -/
theorem zero_margin (h : 1/10^55 < densityE 0.4601)
    (hb : β ∈ Icc 0.4601 (1/2 : ℝ)) (hz : densityE β = 0) :
    0.4601 + 2/10^28 < β := by
  have hi := density_at_zero (α := 0.4601) ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hb.1], hb.2⟩ hz
  have lo := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.4601) hb.1 2) (density_nonneg (α := 0.4601)
      ⟨by norm_num, by norm_num⟩)
  by_contra! he
  have u := pow_le_pow_left₀ (sub_nonneg.mpr hb.1) (show β-0.4601 ≤ 2/10^28 by linarith) 2
  linarith only [u, lo, h, hi]

end Theory.KitaevLimit
