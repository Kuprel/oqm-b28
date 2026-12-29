import Kitaev.Cut.Continuation

/-!
# The first positive root of the signed determinant

Here the parameter is ε = 1/α - 2. The index counts the bits of the signed
charge, one less than the number of terms in the linear part. The first
roots decrease with length. Their infimum gives a closed interval of
restoration without any assumption of a single transition.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set KitaevLimit Filter
open scoped Topology

noncomputable section

/-- Completing the square in the two halves costs at most ε per added site. -/
theorem short_lower {e : ℝ} (he : 0 < e) :
    ∀ n (v : Cube n → ℝ), (1-e)*(1-((n:ℝ)+1)*e) * (v ⬝ᵥ v) ≤ q (D e n) v
  | 0, v => by
    rw [q, D, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, Nat.cast_zero]
    exact le_of_eq (by ring)
  | n+1, v => by
    let x : Cube n → ℝ := v ∘ Sum.inl
    let y : Cube n → ℝ := v ∘ Sum.inr
    have h := site he n
    have c : 0 ≤ x ⬝ᵥ x - 4*(x ⬝ᵥ (T n *ᵥ y)) + 4*(y ⬝ᵥ y) := by
      have d := dot_self_nonneg (x - (2:ℝ) • (T n *ᵥ y))
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, unit_image h.tsym h.tsq y, dotProduct_comm (T n *ᵥ y) x] at d
      linarith only [d]
    let w : Cube n ⊕ Cube n → ℝ := v
    change (1-e)*(1-((↑(n+1 : ℕ) : ℝ)+1)*e) * (w ⬝ᵥ w) ≤ q (P e 1 (D e n) (T n)) w
    rw [q_P h, dot_sum w w, Nat.cast_succ]
    change _ * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ q (D e n) x + q (D e n) y +
      4*((1+e) * (y ⬝ᵥ y) - y ⬝ᵥ (J n *ᵥ y)) + (1*e)^2 * (x ⬝ᵥ x + y ⬝ᵥ y) -
      4*(1*e) * (x ⬝ᵥ (T n *ᵥ y))
    linarith only [short_lower he n x, short_lower he n y, h.jle y,
      mul_nonneg he.le c, mul_nonneg he.le (dot_self_nonneg y)]

private theorem start_sign {e : ℝ} (he : 0 < e) :
    ∀ n : ℕ, ((n:ℝ)+1)*e ≤ 1/2 → ∃ u s, Good (D e n) u s ∧ s < 0
  | 0, h => by
    norm_num at h
    refine ⟨fun _ => 1, e-1, ⟨fun _ => zero_le_one, ?_, ?_, fun v => ?_⟩, by linarith⟩
    · show ∑ _x : Unit, (1:ℝ)*1 = 1; simp
    · simp [D, smul_mulVec]
    · rw [q, D, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact le_of_eq (by ring)
  | n+1, h => by
    have h' : ((n:ℝ)+1)*e ≤ 1/2 := by push_cast at h; linarith
    have he' : e ≤ 1/2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have low (m : ℕ) (hm : ((m:ℝ)+1)*e ≤ 1/2) (v : Cube m → ℝ) :
        1/4 * (v ⬝ᵥ v) ≤ q (D e m) v := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg v)) (short_lower he m v)
      nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hm)]
    exact step_sign (site he n) he (κ := 1/4) (by nlinarith)
      (low n h') (low (n+1) h) (start_sign he n h')

variable {n : ℕ} {e : ℝ}

theorem zero_of_singular (hr : (D e n).det = 0)
    {u : Cube n → ℝ} {s : ℝ} (hu : Good (D e n) u s) : s = 0 := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have d := hu.least v
  rw [q, h, zero_dotProduct] at d
  have hp := (dot_self_nonneg v).lt_of_ne (fun eq => hv (dot_self_eq_zero' eq.symm))
  exact by_contradiction fun a => (mul_pos (sq_pos_of_ne_zero a) hp).not_ge d

/-- Every positive root is in [1/(n+1),1]. -/
theorem root_bounds (he : 0 < e) (hr : (D e n).det = 0) :
    1/((n:ℝ)+1) ≤ e ∧ e ≤ 1 := by
  have h := site he n
  obtain ⟨u, s, hu⟩ := exists_good h.dsym h.neg h.conn
  have hz := zero_of_singular hr hu
  have hl := ground_ge he hu
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ (by positivity)]
  by_contra! hh
  have ee : e < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have low := short_lower he n u
  rw [hu.unit, mul_one, q, hu.eig, hz, zero_smul, zero_dotProduct] at low
  exact (mul_pos (sub_pos.mpr ee) (show 0 < 1 - ((n:ℝ)+1)*e by linarith)).not_ge low

/-- Without a positive root up to ε the initial negative sign persists. -/
theorem negative_before_roots (n : ℕ) (he : 0 < e)
    (h : ∀ z ∈ Ioc (0:ℝ) e, (D z n).det ≠ 0) :
    ∃ u s, Good (D e n) u s ∧ s < 0 := by
  let a := min e ((1/2)/((n:ℝ)+1))
  have ha : 0 < a := by unfold a; positivity
  have small : ((n:ℝ)+1)*a ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply continue_sign ha (min_le_left _ _) n (start_sign ha n small)
  intro z hz v hv
  exact Matrix.eq_zero_of_mulVec_eq_zero (h z ⟨ha.trans_le hz.1, hz.2⟩) hv

private theorem root_exists (n : ℕ) :
    ∃ z ∈ Ioc (0:ℝ) 1, (D z n).det = 0 := by
  by_contra! h
  obtain ⟨u, s, hu, hs⟩ := negative_before_roots n zero_lt_one h
  linarith [ground_ge zero_lt_one hu]

/-- The smallest positive zero of the finite determinant in ε. -/
def firstRoot (n : ℕ) : ℝ := sInf {z : ℝ | 0 < z ∧ (D z n).det = 0}

theorem positive_roots_compact (n : ℕ) : IsCompact {z : ℝ | 0 < z ∧ (D z n).det = 0} := by
  have eq : {z : ℝ | 0 < z ∧ (D z n).det = 0} =
      Icc (1/((n:ℝ)+1)) 1 ∩ {z | (D z n).det = 0} := by
    ext z
    exact ⟨fun ⟨hp,hz⟩ => ⟨root_bounds hp hz, hz⟩,
      fun ⟨hp,hz⟩ => ⟨lt_of_lt_of_le (by positivity) hp.1, hz⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_signed n).matrix_det continuous_const)

theorem firstRoot_least (n : ℕ) :
    IsLeast {z : ℝ | 0 < z ∧ (D z n).det = 0} (firstRoot n) := by
  obtain ⟨z, hz, hr⟩ := root_exists n
  exact (positive_roots_compact n).isLeast_sInf ⟨z, hz.1, hr⟩

theorem negative_before_first (he : 0 < e) (h : e < firstRoot n) :
    ∃ u s, Good (D e n) u s ∧ s < 0 := by
  apply negative_before_roots n he
  intro z hz hr
  exact h.not_ge (((firstRoot_least n).2 ⟨hz.1, hr⟩).trans hz.2)

/-- A zero at one size gives a strictly positive signed eigenvalue at the
next, so there must already have been a smaller root there. -/
theorem firstRoot_strictAnti : StrictAnti firstRoot := by
  apply strictAnti_nat_of_succ_lt
  intro n
  obtain ⟨hp, hr⟩ := (firstRoot_least n).1
  have h := site hp n
  obtain ⟨u, s, hu⟩ := exists_good h.dsym h.neg h.conn
  have hs := zero_of_singular hr hu
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · have g := site hp (n+1)
    obtain ⟨v, r, hv⟩ := exists_good g.dsym g.neg g.conn
    have hr' : (D (firstRoot n) (n+1)).det = 0 := heq.symm ▸ (firstRoot_least (n+1)).1.2
    have hz := zero_of_singular hr' hv
    linarith only [hs, hz, signed_step h hp hu hv]
  · obtain ⟨v, r, hv, hl⟩ := negative_before_first hp hlt
    linarith only [hs, hl, signed_step h hp hu hv]

/-- The parameter approached by the first finite roots. -/
def rootLimit : ℝ := ⨅ n, firstRoot n

theorem firstRoot_bdd : BddBelow (range firstRoot) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (firstRoot_least n).1.1.le

theorem firstRoot_tendsto : Tendsto firstRoot atTop (𝓝 rootLimit) :=
  tendsto_atTop_ciInf firstRoot_strictAnti.antitone firstRoot_bdd

theorem rootLimit_lt (n : ℕ) : rootLimit < firstRoot n :=
  lt_of_le_of_lt (ciInf_le firstRoot_bdd (n+1)) (firstRoot_strictAnti n.lt_succ_self)

theorem rootLimit_mem : rootLimit ∈ Ico (0:ℝ) 1 := by
  have b := (root_bounds (firstRoot_least 0).1.1 (firstRoot_least 0).1.2).2
  exact ⟨le_ciInf fun n => (firstRoot_least n).1.1.le, (rootLimit_lt 0).trans_le b⟩

/-- The entire interval up to the limiting first root in ε has zero
energy density. No uniqueness of the finite roots is assumed. -/
theorem density_zero_root_interval {α : ℝ}
    (ha : 1/(2+rootLimit) ≤ α) (hb : α ≤ 1/2) : densityE α = 0 := by
  rcases hb.eq_or_lt with rfl | hb
  · exact density_half
  obtain ⟨lo,hi⟩ := rootLimit_mem
  have h : 1 ≤ α * (2+rootLimit) := (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mp ha
  have hp : 0 < α := lt_of_lt_of_le (by positivity) ha
  have h3 : 1/3 < α := by nlinarith
  have he : 0 < (1-2*α)/α := div_pos (by linarith) hp
  have hle : (1-2*α)/α ≤ rootLimit := (div_le_iff₀ hp).mpr (by linarith)
  choose u s hu hs using fun n => negative_before_first he (hle.trans_lt (rootLimit_lt n))
  exact density_zero_of_cofinal_sign h3 hb (s := s) (fun n => ⟨_, hu n⟩)
    (fun n => ⟨n, le_rfl, (hs n).le⟩)

/-- It suffices to exclude roots at arbitrarily large sizes. -/
theorem le_rootLimit_iff :
    e ≤ rootLimit ↔ ∀ n : ℕ, ∃ m ≥ n, ∀ z ∈ Ioc (0:ℝ) e, (D z m).det ≠ 0 := by
  constructor
  · intro h n
    refine ⟨n, le_rfl, ?_⟩
    intro z hz hr
    exact (rootLimit_lt n).not_ge
      (((firstRoot_least n).2 ⟨hz.1, hr⟩).trans (hz.2.trans h))
  · intro h
    apply le_ciInf
    intro n
    obtain ⟨m, hm, hf⟩ := h n
    apply le_trans _ (firstRoot_strictAnti.antitone hm)
    obtain ⟨hp, hr⟩ := (firstRoot_least m).1
    exact le_of_not_gt fun hlt => hf _ ⟨hp, hlt.le⟩ hr

/-- This form accepts a bound that depends on both the length and ε. -/
theorem le_rootLimit_of_square
    (low : ∀ z ∈ Ioc (0:ℝ) e, ∀ n, ∃ k : ℝ, 0 < k ∧
      ∀ v : Cube n → ℝ, k * (v ⬝ᵥ v) ≤ q (D z n) v) : e ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz hr
  obtain ⟨k, hk, hl⟩ := low z hz n
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have h := hl v
  rw [q, he, zero_dotProduct] at h
  exact (mul_pos hk ((dot_self_nonneg v).lt_of_ne
    (fun eq => hv (dot_self_eq_zero' eq.symm)))).not_ge h

/-- The first zero is bounded above by the endpoint obtained from the first roots. -/
theorem first_zero_le_root_endpoint {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 1/(2+rootLimit) := by
  have h := rootLimit_mem.1
  have hb : 1/(2+rootLimit) ≤ 1/2 :=
    (div_le_iff₀ (by positivity : 0 < 2+rootLimit)).mpr (by linarith)
  exact hp.2 ⟨⟨by positivity, hb⟩, density_zero_root_interval le_rfl hb⟩

/-- Any positive density forces a determinant zero for every sufficiently large size. -/
theorem eventually_singular {α : ℝ} (ha : 0 < α) (hb : α ≤ 1/2)
    (hp : 0 < densityE α) :
    ∀ᶠ n in atTop, ∃ z ∈ Ioo (0:ℝ) ((1-2*α)/α), (D z n).det = 0 := by
  have h : α < 1/(2+rootLimit) :=
    lt_of_not_ge fun hg => hp.ne' (density_zero_root_interval hg hb)
  have lo := rootLimit_mem.1
  have hu := (lt_div_iff₀ (by positivity : 0 < 2+rootLimit)).mp h
  have hlt : rootLimit < (1-2*α)/α := (lt_div_iff₀ ha).mpr (by linarith)
  filter_upwards [firstRoot_tendsto.eventually (gt_mem_nhds hlt)] with n hn
  exact ⟨firstRoot n, ⟨(firstRoot_least n).1.1, hn⟩, (firstRoot_least n).1.2⟩

end
end Theory.KitaevCut
