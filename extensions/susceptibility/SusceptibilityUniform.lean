import SusceptibilityTrial

/-!
# Uniform control down to arbitrarily small first coefficients

One may sample different coefficients at every size. No lower bound
on the coefficients is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem relative_small (ht : 0 < t) (hz : bulk t = 0) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ Ioc (0:ℝ) t, deficit t r n / r < x := by
  have h := loss_small ht hz (by positivity : 0 < x^2 / 2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+1),
    saturated ht hz (by positivity : 0 < x*(x*t))] with n hn he r hr
  rcases le_total (x*t) r with a|a
  · exact (div_lt_iff₀ hr.1).mpr
      ((he r ⟨hr.1.le,hr.2⟩).trans_le (mul_le_mul_of_nonneg_left a hx.le))
  cases n with
  | zero => omega
  | succ n =>
    have b : r/(2*t) ≤ x/2 :=
      (div_le_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith only [a])
    have c := pow_le_pow_left₀ (div_nonneg hr.1.le (by positivity)) b 2
    by_contra! hw
    linarith only [pow_le_pow_left₀ hx.le hw 2,relative_le ht hr.1 n,
      c,hN n (by omega),sq_pos_of_pos hx]

theorem zero_iff_relative (ht : 0 < t) :
    bulk t = 0 ↔ ∀ x : ℝ, 0 < x →
      ∀ᶠ n : ℕ in atTop, ∀ r ∈ Ioc (0:ℝ) t, deficit t r n / r < x := by
  refine ⟨fun hz _ hx => relative_small ht hz hx,fun h => zero_of_small ht ?_⟩
  intro x hx N
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (h x hx)).exists
  exact ⟨n,hn,t,⟨ht,le_rfl⟩,(he t ⟨ht,le_rfl⟩).le⟩

theorem zero_iff_varying (ht : 0 < t) {R : ℕ → ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, R n ∈ Ioc (0:ℝ) t) :
    bulk t = 0 ↔ Tendsto (fun n => deficit t (R n) n / R n) atTop (𝓝 0) := by
  constructor
  · intro hz
    refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
    · filter_upwards [hr] with n hn
      exact hx.trans_le (div_nonneg (deficit_bounds ht hn.1.le n).1 hn.1.le)
    · filter_upwards [hr,relative_small ht hz hx] with n hn he
      exact he _ hn
  · intro h
    apply zero_of_small ht
    intro x hx N
    obtain ⟨n,hn,he,hx'⟩ :=
      ((eventually_ge_atTop N).and (hr.and ((tendsto_order.mp h).2 _ hx))).exists
    exact ⟨n,hn,_,he,hx'.le⟩

theorem zero_iff_gain (ht : 0 < t) {R : ℕ → ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, R n ∈ Ioc (0:ℝ) t) :
    bulk t = 0 ↔ Tendsto (fun n =>
      (inserted t (R n) n - total t n) / (R n)^2) atTop (𝓝 0) := by
  constructor
  · intro hz
    refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
    · filter_upwards [hr] with n hn
      exact hx.trans_le (div_nonneg ((sq_nonneg _).trans (improve ht hn.1.le n))
        (sq_nonneg _))
    · have ha : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hb := loss_small ht hz (half_pos hx)
      obtain ⟨N,hN⟩ := eventually_atTop.mp hb
      have htot : BddAbove (Set.range (total t)) :=
        ⟨1/2,by rintro _ ⟨n,rfl⟩;exact (total_bounded ht hz n).le⟩
      have hc := (tendsto_atTop_ciSup (total_mono ht) htot).eventually
        (Ioi_mem_nhds (show (⨆ i, total t i)-x*(Real.sqrt x*t)^2 < ⨆ i, total t i by
          exact sub_lt_self _ (by positivity)))
      filter_upwards [eventually_ge_atTop (N+1),hr,hc] with n hn he hc'
      rcases le_total (Real.sqrt x*t) (R n) with a|a
      · have hh : (⨆ i, total t i)-x*(Real.sqrt x*t)^2 < total t n := hc'
        have hd := inserted_mono ht he.1.le he.2 n
        rw [inserted_end ht] at hd
        apply (div_lt_iff₀ (sq_pos_of_pos he.1)).mpr
        linarith only [hh,hd,le_ciSup htot (n+1),mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) a 2) hx.le]
      cases n with
      | zero => omega
      | succ n =>
        have b : R (n+1)/(2*t) ≤ Real.sqrt x/2 :=
          (div_le_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith only [a])
        have c := pow_le_pow_left₀ (div_nonneg he.1.le (by positivity)) b 2
        linarith only [gain_bound ht he.1 n,c,hN n (by omega),Real.sq_sqrt hx.le,hx]
  · intro h
    apply zero_of_small ht
    intro x hx N
    obtain ⟨n,hn,he,hx'⟩ :=
      ((eventually_ge_atTop N).and (hr.and ((tendsto_order.mp h).2 _ (sq_pos_of_pos hx)))).exists
    refine ⟨n,hn,_,he,?_⟩
    have a : (deficit t (R n) n / R n)^2 < x^2 := by
      rw [div_pow]
      exact (div_le_div_of_nonneg_right (improve ht he.1.le n) (sq_nonneg _)).trans_lt hx'
    nlinarith only [a,hx]

end
end Theory.KitaevCut.Susceptibility
