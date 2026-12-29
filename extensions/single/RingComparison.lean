import RingWeight

/-!
# A finite-ring criterion for the absence of reentrant positive density

This criterion is an equivalence. No monotonicity of the ground vector
is assumed in establishing it.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring.Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}

open Set

variable {α β p : ℝ}

/-- The reference configuration has exactly one occupied site. -/
def ref (n : ℕ) : Bits (n+3) := flip 0 (fun _ => 1)

theorem ref_neg (n : ℕ) : negative (ref n) := by
  rw [ref,negative,parity_flip,parity_vacuum]

private theorem select (h : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u ∈ eigenspace (n+3) α (ringE α n), u (ref n) ≠ 0 :=
  exists_at (by omega) h (ring_ground α n) (ref_neg n)

/-- The fraction of the odd amplitude on single occupations. -/
def ratio (α : ℝ) (n : ℕ) : ℝ :=
  if h : α ∈ Ioo (0:ℝ) (1/2) then
    let u := (select h n).choose
    singleMass u / oddMass u
  else 0

def weight (α : ℝ) (n : ℕ) : ℝ := (2:ℝ)^(n+2) * ratio α n ^ 2

theorem weight_ge (α : ℝ) (n : ℕ) : 0 ≤ weight α n := by
  unfold weight
  positivity

theorem energy (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    2 * ringE α n = (1-2*α)^2 * weight α n := by
  have h := (select ha n).choose_spec
  rw [energy_by_mass (by omega) ha (ring_ground α n) (ref_neg n) h.1 h.2,
      weight,ratio,dite_eq_left ha]
  dsimp
  ring

theorem any_vector (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ)
    {u : Bits (n+3) → ℂ} (hu : u ∈ eigenspace (n+3) α (ringE α n))
    (hne : u (ref n) ≠ 0) : ratio α n = singleMass u / oddMass u := by
  have h := energy_by_mass (by omega) ha (ring_ground α n) (ref_neg n) hu hne
  rw [energy ha,weight,show n+3-1=n+2 by omega] at h
  have he : (ratio α n)^2 = (singleMass u / oddMass u)^2 := by
    have hp : 0 < 1-2*α := by linarith [ha.2]
    apply mul_left_cancel₀ (show (1-2*α)^2 * 2^(n+2) ≠ 0 by positivity)
    rw [mul_assoc,h]
    ring
  have pos (v : Bits (n+3) → ℂ) (h' : v (ref n) ≠ 0) :
      0 ≤ singleMass v / oddMass v :=
    div_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _)) (mass_pos (ref_neg n) h').le
  refine (sq_eq_sq₀ ?_ (pos u hne)).mp he
  rw [ratio,dite_eq_left ha]
  exact pos _ (select ha n).choose_spec.2

theorem zero_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    densityE α = 0 ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, weight α n ≤ C := by
  have hi := Ioo_subset_Icc_self ha
  have hp : 0 < 1-2*α := by linarith [ha.2]
  constructor
  · intro h
    refine ⟨18 / (1-2*α)^2,by positivity,fun n => ?_⟩
    apply (le_div_iff₀ (by positivity : 0 < (1-2*α)^2)).mpr
    rw [mul_comm,← energy ha]
    have t := (abs_le.mp (ring_error hi n)).2
    rw [h,mul_zero] at t
    linarith
  rintro ⟨C,hC,hw⟩
  by_contra ne
  have d : 0 < densityE α := lt_of_le_of_ne (density_nonneg hi) (Ne.symm ne)
  obtain ⟨n,hn⟩ := exists_nat_gt ((18+(1-2*α)^2*C)/(2*densityE α))
  have hs := (div_lt_iff₀ (by positivity : 0 < 2*densityE α)).mp hn
  have t := (abs_le.mp (ring_error hi n)).1
  push_cast at t
  have u := mul_le_mul_of_nonneg_left (hw n) (sq_nonneg (1-2*α))
  rw [← energy ha] at u
  linarith

def Comparison : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1/2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, weight β n ≤ C * (1+weight α n)

private theorem bounded_ratio (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hd : 0 < densityE α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, weight β n ≤ C * (1+weight α n) := by
  have h1 : 0 < 1-2*α := by linarith [ha.2]
  have h2 : 0 < 1-2*β := by linarith [hb.2]
  have h3 := density_nonneg (Ioo_subset_Icc_self hb)
  let k := 2*densityE β / densityE α
  have hk : 0 ≤ k := by unfold k; positivity
  have he : k * densityE α = 2*densityE β := div_mul_cancel₀ _ hd.ne'
  refine ⟨(18+9*k+k*(1-2*α)^2) / (1-2*β)^2,by positivity,fun n => ?_⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (1-2*β)^2)).mpr
  rw [mul_comm (weight β n), ← energy hb]
  have ta := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).1
  have tb := (abs_le.mp (ring_error (Ioo_subset_Icc_self hb) n)).2
  have ea := energy ha n
  have u := weight_ge α n
  nlinarith only [tb, mul_le_mul_of_nonneg_left ta hk, congrArg (fun x => ((n+3 : ℕ):ℝ)*x) he,
    congrArg (fun x => k*x) ea, u, mul_nonneg hk u, mul_nonneg hk (sq_nonneg (1-2*α)),
    mul_nonneg (mul_nonneg hk (sq_nonneg (1-2*α))) u, mul_nonneg hk ((ring_bottom α n).nonneg
      (energy_psd (charge_herm (by omega) α)))]

theorem interval_iff (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hpos : 0 < p) :
    (∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) ↔ Comparison := by
  constructor
  · intro h α β hα hlt hβ
    have hi : α ∈ Ioo (0:ℝ) (1/2) := ⟨hα,hlt.trans hβ⟩
    have hj : β ∈ Ioo (0:ℝ) (1/2) := ⟨hα.trans hlt,hβ⟩
    by_cases hz : densityE α = 0
    · have he := h β ⟨(hp.2 ⟨Ioo_subset_Icc_self hi,hz⟩).trans hlt.le,hβ.le⟩
      obtain ⟨C,hC,hw⟩ := (zero_iff hj).mp he
      exact ⟨C,hC,fun n => (hw n).trans (by linarith [mul_nonneg hC (weight_ge α n)])⟩
    exact bounded_ratio hi hj (lt_of_le_of_ne (density_nonneg (Ioo_subset_Icc_self hi)) (Ne.symm hz))
  intro h a ha
  rcases ha.2.eq_or_lt with rfl|hβ
  · exact density_half
  rcases ha.1.eq_or_lt with rfl|hlt
  · exact hp.1.2
  have hi : p ∈ Ioo (0:ℝ) (1/2) := ⟨hpos,hlt.trans hβ⟩
  have hj : a ∈ Ioo (0:ℝ) (1/2) := ⟨hpos.trans hlt,hβ⟩
  obtain ⟨C,hC,hw⟩ := h p a hpos hlt hβ
  obtain ⟨D,hD,hw'⟩ := (zero_iff hi).mp hp.1.2
  exact (zero_iff hj).mpr ⟨C*(1+D), by positivity, fun n =>
    (hw n).trans (mul_le_mul_of_nonneg_left (by linarith [hw' n]) hC)⟩

theorem comparison_of_antitone
    (h : ∀ n, AntitoneOn (fun a => ratio a n) (Ioo (0:ℝ) (1/2))) : Comparison := by
  intro α β hα hlt hβ
  have hi : α ∈ Ioo (0:ℝ) (1/2) := ⟨hα,hlt.trans hβ⟩
  have hj : β ∈ Ioo (0:ℝ) (1/2) := ⟨hα.trans hlt,hβ⟩
  refine ⟨1,by norm_num,fun n => ?_⟩
  have h0 : 0 ≤ ratio β n := by
    rw [ratio,dite_eq_left hj]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (mass_pos (ref_neg n) (select hj n).choose_spec.2).le
  have hu := (sq_le_sq₀ h0 (h0.trans (h n hi hj hlt.le))).mpr (h n hi hj hlt.le)
  have hh := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^(n+2) by positivity)
  unfold weight
  linarith

end
end Theory.KitaevPauli.Ring.Single
