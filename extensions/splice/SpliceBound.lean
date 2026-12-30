import SpliceCross

/-!
# A strict bound at every zero of the bulk density
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

theorem split_norm (he : 0 < e) {w : Cube (n+1+n) → ℝ}
    (hw : Good (slide e n t) w 0) : q (split e n) w = (1-t)^2 := by
  have h : split e n = slide e n t + (1-t) • coupled n := by
    rw [join_eq,slide,sub_smul,one_smul]
    abel
  rw [q,h,add_mulVec,hw.eig,zero_smul,zero_add,smul_mulVec,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,unit_image (coupled_tr he n)
    (coupled_sq he n),hw.unit,mul_one,pow_two]

theorem two_arms (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s)
    (hn : NegativeAt e (n+1+n)) : 2*s^2 < 1 := by
  obtain ⟨t,ht,w,hw⟩ := crossing he hn
  obtain ⟨v,hv,_⟩ := separated he hu
  have h := hv.least w
  rw [hw.unit,mul_one,split_norm he hw,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h.trans_lt (by nlinarith [ht.1,ht.2])

theorem strict (he : 0 < e) (hz : bulk e = 0) {u : Cube n → ℝ}
    (hu : Good (arm e n) u s) : s^2 < 1/2 := by
  linarith [two_arms he hu (negative_of_zero he hz _)]

theorem singleton_bound (he : 0 < e) (hz : bulk e = 0) {u : Cube n → ℝ}
    (hu : Good (arm e n) u s) :
    √2 * e * (1 + singles n u / u (vac n)) < 1 := by
  rw [mul_assoc,← ratio he hu]
  have h : (√2*s)^2 < 1 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact two_arms he hu (negative_of_zero he hz _)
  nlinarith

open KitaevPauli KitaevBlock UnsolvedTargets.Kitaev
open scoped ComplexOrder
variable {α : ℝ}

theorem cut_trial (hr : 1-α = α*(1+e)) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) :
    cutE α (n+1) ≤ (α^2/2) * q (A e n) u := by
  have estimate := (cut_bottom n α).1.dotProduct_mulVec_nonneg (cast n u)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (block_herm _ _), smul_eq_mul, smul_eq_mul,
    block_link hr, nsq_smul, nsq_cast, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, pow_two (sgn _), sgn_sq, one_mul, hu] at estimate
  have r := (Complex.le_def.mp estimate).1
  simp [pow_two] at r
  unfold q
  linarith only [r]

theorem density_bound (he : 0 < e) (ha : α ∈ Icc (0:ℝ) (1/2))
    (hr : 1-α = α*(1+e)) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) :
    ((n : ℝ) + 1) * densityE α ≤ (α^2/2) * (3 * (q (arm e n) u + 1) + 1) := by
  have hA : A e n = arm e n + T n := by unfold A arm;abel
  have h : q (A e n) u ≤ 3 * (q (arm e n) u + 1) := by
    have h0 := dot_add3 (arm e n *ᵥ u) (T n *ᵥ u) 0
    rw [add_zero,zero_dotProduct,add_zero,unit_image (site he n).tsym (site he n).tsq,hu] at h0
    rw [q,hA,add_mulVec]
    unfold q
    linarith
  have h1 := (cut_bounds ha (n := n+1) (by omega)).2
  rw [Nat.cast_add,Nat.cast_one] at h1
  linarith only [h1,cut_trial hr hu,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ α^2/2)]

theorem bounded_forces_zero (he : 0 < e) (K : ℝ)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ u : Cube n → ℝ,
      u ⬝ᵥ u = 1 ∧ q (arm e n) u ≤ K) : bulk e = 0 := by
  let a := 1/(2+e)
  have ha : a ∈ Icc (0:ℝ) (1/2) :=
    ⟨by unfold a; positivity,(div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)⟩
  have hr : 1-a = a*(1+e) := by unfold a;field_simp;ring
  change densityE a = 0
  by_contra hn
  have hp := (density_nonneg ha).lt_of_ne (Ne.symm hn)
  obtain ⟨N,hN⟩ := exists_nat_gt ((a^2/2)*(3*(K+1)+1)/densityE a)
  obtain ⟨j,hj,u,hu,hq⟩ := h N
  have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
  have mx := mul_le_mul_of_nonneg_right hj' hp.le
  have bad := (div_lt_iff₀ hp).mp hN
  have hh := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ a^2/2)
  linarith only [density_bound he ha hr hu,mx,bad,hh,hp]

end
end Theory.KitaevCut.Splice
