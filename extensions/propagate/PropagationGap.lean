import PropagationBlock

/-!
# A uniform gap in the normalized response at positive bulk energy

A single finite energy estimate supplies a positive lower bound valid
at every longer chain with two spare sites. The coefficient can be
chosen independently for every length and can tend to zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem gap_of_block (ht : 0 < t) (hy : 0 < y)
    (hb : (1+t)^2 + slope t m*y < total t m)
    (hn : m+2 ≤ n) (hr : 0 < r) (hrt : r ≤ t) :
    threshold t m y < deficit t r n / r := by
  by_contra! h
  have a := small_bond_energy ht hr hrt hn hy h
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ 1+t-r)
    (sub_le_self (1+t) hr.le) 2
  linarith only [hb,a,b]

theorem large_block (ht : 0 < t) (hp : 0 < bulk t) (K : ℝ) :
    ∃ m : ℕ, K < total t m := by
  by_contra! h
  apply hp.ne'
  apply bounded_forces_zero ht K
  intro m
  obtain ⟨u,s,hu⟩ := exists_arm ht m
  exact ⟨m,le_rfl,u,hu.unit,by rw [arm_value hu,← total_eq ht hu];exact h m⟩

theorem uniform_gap (ht : 0 < t) (hp : 0 < bulk t) :
    ∃ x : ℝ, 0 < x ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r ∈ Ioc (0:ℝ) t, x < deficit t r n / r := by
  obtain ⟨m,hm⟩ := large_block ht hp ((1+t)^2)
  have hs : 0 < slope t m := by unfold slope;positivity
  let y := (total t m - (1+t)^2)/(2*slope t m)
  have hy : 0 < y := div_pos (sub_pos.mpr hm) (by positivity)
  have h : (1+t)^2 + slope t m*y < total t m := by
    have q : 2*slope t m*y = total t m - (1+t)^2 := by unfold y;field_simp
    linarith only [q,hm]
  refine ⟨threshold t m y,threshold_pos ht m hy,?_⟩
  filter_upwards [eventually_ge_atTop (m+2)] with n hn r hr
  exact gap_of_block ht hy h hn hr.1 hr.2

theorem nonnegative (ht : 0 < t) : 0 ≤ bulk t :=
  density_nonneg (show 1/(2+t) ∈ Icc (0:ℝ) (1/2) from
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩)

theorem zero_of_small (ht : 0 < t)
    (h : ∀ x : ℝ, 0 < x → ∀ N : ℕ, ∃ n ≥ N, ∃ r ∈ Ioc (0:ℝ) t,
      deficit t r n / r ≤ x) : bulk t = 0 := by
  by_contra hne
  obtain ⟨x,hx,he⟩ := uniform_gap ht (lt_of_le_of_ne (nonnegative ht) (Ne.symm hne))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨n,hn,r,hr,hr'⟩ := h x hx N
  exact (hN n hn r hr).not_ge hr'

theorem zero_iff_fixed (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t) :
    bulk t = 0 ↔ Tendsto (bond t r) atTop (𝓝 r) := by
  refine ⟨fun h => bond_limit ht h ⟨hr.le,hrt⟩,fun h => zero_of_small ht ?_⟩
  intro x hx N
  obtain ⟨n,hn,hb⟩ := ((eventually_ge_atTop N).and (h.eventually (Ioi_mem_nhds
    (show r-x*r < r by linarith only [mul_pos hx hr])))).exists
  refine ⟨n,hn,r,⟨hr,hrt⟩,(div_le_iff₀ hr).mpr ?_⟩
  have hb' : r-x*r < bond t r n := hb
  unfold deficit
  linarith only [hb']

theorem zero_iff_uniform_chain (ht : 0 < t) :
    bulk t = 0 ↔ Tendsto (bond t t) atTop (𝓝 t) :=
  zero_iff_fixed ht ht le_rfl

end
end Theory.KitaevCut.Propagation
