import Kitaev.Cut.Criterion

/-!
# Energy density at finite determinant roots

At a root, only the two end operators act on the zero mode after
restoring the cut terms. For at least one free bit they anticommute.
The resulting trial state has cut energy exactly α².
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set Filter KitaevLimit KitaevPauli KitaevBlock
open scoped ComplexOrder Topology
noncomputable section
variable {e α : ℝ} {n : ℕ}

private theorem ends_anti (n : ℕ) : T (n+1) * L (n+1) = -(L (n+1) * T (n+1)) := by
  change (fromBlocks 0 1 1 0 * fromBlocks (L n) 0 0 (-L n) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) =
    -(fromBlocks (L n) 0 0 (-L n) * fromBlocks 0 1 1 0)
  erw [fromBlocks_multiply, fromBlocks_multiply]
  ext (x|x) (y|y) <;> simp

private theorem cut_trial (he : 0 < e) (hr : 1-α = α*(1+e))
    (hz : (D e (n+1)).det = 0) : cutE α (n+1+1) ≤ α^2 := by
  obtain ⟨u,hu,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hp := (dot_self_nonneg u).lt_of_ne fun h => hu (dot_self_eq_zero' h.symm)
  have st := site he (n+1)
  have norm : q (A e (n+1)) u = 2 * (u ⬝ᵥ u) := by
    have h : T (n+1) *ᵥ u ⬝ᵥ (L (n+1) *ᵥ u) = -(L (n+1) *ᵥ u ⬝ᵥ (T (n+1) *ᵥ u)) := by
      rw [← symm_dot st.tsym, ← symm_dot (L_symm _), mulVec_mulVec, mulVec_mulVec,
        ends_anti, neg_mulVec, dotProduct_neg]
    rw [q, A, add_mulVec, add_mulVec, hzero, zero_add]
    simp only [add_dotProduct, dotProduct_add, unit_image st.tsym st.tsq,
      unit_image (L_symm _) (L_sq _)]
    linarith only [h]
  have estimate := (cut_bottom (n+1) α).1.dotProduct_mulVec_nonneg (cast (n+1) u)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (block_herm _ _), smul_eq_mul, smul_eq_mul,
    block_link hr, nsq_smul, nsq_cast, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, pow_two (sgn _), sgn_sq, one_mul] at estimate
  unfold q at norm
  rw [norm] at estimate
  have r := (Complex.le_def.mp estimate).1
  simp [pow_two] at r
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [r]

theorem root_energy (he : 0 < e) (hr : (D e (n+1)).det = 0) :
    0 < bulk e ∧ ((n:ℝ)+2) * bulk e ≤ 3/2 * (1/(2+e))^2 := by
  have ha : 1/(2+e) ∈ Icc 0 (1/2 : ℝ) :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)⟩
  have trial := cut_trial he (α := 1/(2+e)) (by field_simp; ring) hr
  have h := (cut_bounds ha (n := n+1+1) (by omega)).2
  push_cast at h
  refine ⟨bulk_pos_of_root he hr, ?_⟩
  unfold bulk
  linarith only [trial,h]

theorem bulk_continuous : ContinuousOn bulk (Ici 0) := by
  refine density_continuous.comp (f := fun x : ℝ => 1/(2+x))
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_) ?_
  · intro x hx
    have h : 0 ≤ x := hx
    change 2+x ≠ 0
    positivity
  · intro x hx
    have h : 0 ≤ x := hx
    exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2+x)).mpr (by linarith)⟩

/-- Every limit of roots with lengths tending to infinity has zero density. -/
theorem bulk_zero_of_roots {z : ℕ → ℝ} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hz : Tendsto z atTop (𝓝 e))
    (hr : ∀ i, 0 < z i ∧ (D (z i) (m i)).det = 0) : bulk e = 0 := by
  have he : 0 ≤ e := ge_of_tendsto' hz fun i => (hr i).1.le
  have cont : Tendsto (fun i => bulk (z i)) atTop (𝓝 (bulk e)) := (bulk_continuous e he).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz,
      (Eventually.of_forall fun i => show z i ∈ Ici 0 from (hr i).1.le)⟩)
  have hp : 0 ≤ bulk e := ge_of_tendsto' cont fun i => (bulk_pos_of_root (hr i).1 (hr i).2).le
  by_contra ne
  have pos : 0 < bulk e := hp.lt_of_ne (Ne.symm ne)
  obtain ⟨i, h1, h2, h3⟩ := ((cont.eventually (Ioi_mem_nhds
    (show bulk e / 2 < bulk e by linarith))).and
    (((tendsto_natCast_atTop_atTop.comp hm).eventually
      (eventually_gt_atTop (1 / (bulk e / 2)))).and (hm.eventually (eventually_gt_atTop 0)))).exists
  have hi : bulk e / 2 < bulk (z i) := h1
  have hj : 1 < (m i : ℝ) * (bulk e / 2) := (div_lt_iff₀ (by positivity)).mp h2
  have hk := (mul_lt_mul_of_pos_left hi (by exact_mod_cast (show 0 < m i from h3) : 0 < (m i:ℝ)))
  obtain ⟨a,b⟩ := hr i
  obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (show m i ≠ 0 from (show 0 < m i from h3).ne')
  rw [hk'] at b hj hk
  have bound := (root_energy a b).2
  have cap := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(2+z i))
    (show 1/(2+z i) ≤ 1/2 from (div_le_iff₀ (by positivity)).mpr (by linarith)) 2
  push_cast at hj hk
  linarith only [bound,cap,hj,hk,hi,pos]

end
end Theory.KitaevCut
