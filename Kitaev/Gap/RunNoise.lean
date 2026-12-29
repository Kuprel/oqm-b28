import Kitaev.Gap.RunCost
import Kitaev.Gap.RingMix

/-!
# Reusing the localization certificate in the commutator estimate

The squared change in the run count is at most 17 times the number of
changed run indicators. The latter is already controlled by the noise
certificates. This lets us estimate the expectation in the eigenvector.
-/

set_option autoImplicit false
namespace Theory.KitaevGap.Ring
open Matrix Theory.ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevPauli KitaevPauli.Ring
open scoped Fin.CommRing
noncomputable section
variable {N : ℕ} [NeZero N] {α L : ℝ}

private theorem norm_pair (v : Bits N → ℂ) (x y : Bits N) :
    fre v x * fre v y + fim v x * fim v y ≤ ‖v x‖ * ‖v y‖ := by
  have h : (fre v x * fre v y + fim v x * fim v y)^2 ≤ (‖v x‖ * ‖v y‖)^2 := by
    rw [mul_pow, ← split_norm, ← split_norm]
    linarith only [sq_nonneg (fre v x * fim v y - fim v x * fre v y)]
  exact le_of_sq_le_sq h (by positivity)

/-- Taking absolute values of the amplitudes costs no energy. -/
theorem norm_energy {v : Bits N → ℂ} (hN : 2 < N) (hα : α ∈ Set.Ioc (0:ℝ) (1/2))
    (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v) (hs : ∀ x, ¬ negative x → v x = 0) :
    EF (1/α-1) (fun x => ‖v x‖) ≤ 2*L/α^2 * sq v := by
  have eig (f : Bits N → ℝ) (h : ∀ x, Fr (1/α-1) f x = 2*L/α^2 * f x) :
      EF (1/α-1) f = 2*L/α^2 * ∑ x, f x^2 := by
    rw [EF_row, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h]; ring
  rw [← split_one, mul_add, ← eig _ (fun x => (Fr_eigen hα hN hv hs x).1),
    ← eig _ (fun x => (Fr_eigen hα hN hv hs x).2)]
  have g : 1 ≤ 1/α-1 := by
    have := one_div_le_one_div_of_le hα.1 hα.2
    norm_num at this ⊢
    linarith
  simp only [EF, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
  rw [← split_norm v x]
  have h := mul_le_mul_of_nonneg_left (norm_pair v x (pairFlip (i+1) x))
    (sub_nonneg.mpr ((Ls_le x i).trans g))
  linarith only [h]

private theorem cnt_sq (hN : 17 ≤ N) (i : Fin N) (x : Bits N) :
    (cnt 16 (pairFlip i x) - cnt 16 x)^2 ≤
      17 * ∑ j, |run 16 j x - run 16 j (pairFlip i x)| := by
  rw [← sq_abs, pow_two, abs_sub_comm]
  have h := cnt_pair hN i x
  rw [abs_sub_comm] at h
  refine mul_le_mul h ?_ (abs_nonneg _) (by norm_num)
  rw [cnt, cnt, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Use the same localization cost as the ring certificate. -/
theorem dd_noise (hN : 17 ≤ N) (hα : α ∈ Set.Ioc (0:ℝ) (1/2))
    {v : Bits N → ℂ} (hs : ∀ x, ¬ negative x → v x = 0) :
    |(star v ⬝ᵥ (dd (cnt 16) (hamiltonian N α) *ᵥ v)).re| ≤
      17/4 * Noi (1/α-1) 16 (fun x => ‖v x‖) := by
  have h2 : 2 < N := by omega
  have g : 1 ≤ 1/α-1 := by
    have := one_div_le_one_div_of_le hα.1 hα.2
    norm_num at this ⊢
    linarith
  have wt (x : Bits N) (j : Fin N) :
      ‖(-(((ringRule hα h2 0).weight x j * gauge x * gauge (pairFlip (j+1) x) : ℝ):ℂ))‖ ≤
        1/4 * (1/α-1-Ls x j) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, gauge_one,
      gauge_one, mul_one, mul_one]
    have hm := sub_nonneg.mpr ((Ls_le x j).trans g)
    have eq : (ringRule hα h2 0).weight x j = α^2*(1/α-1-Ls x j) := by
      show α*(1-α+α*z (x j)) = _
      have := hα.1
      rw [Ls]
      field_simp
      ring
    rw [eq, abs_of_nonneg (mul_nonneg (sq_nonneg _) hm)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hα.1,hα.2]) hm
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Noi, Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N)) (t := Finset.univ (α := Bits N))]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Pi.star_apply, norm_mul, norm_star]
  by_cases hx : v x = 0
  · rw [hx, norm_zero, zero_mul]
    simp
  rw [dd_row (ham_row hα h2 (by by_contra h; exact hx (hs x h)))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hc := mul_le_mul (wt x j) (cnt_sq hN (j+1) x) (sq_nonneg _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ((Ls_le x j).trans g)))
  have he := mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg (v x))
    (norm_nonneg (v (pairFlip (j+1) x))))
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  linarith only [he]

private theorem noise_span {r s u v d f e : ℝ} (h : s < r)
    (a : NoiseLow r 16 45 70 u d) (b : NoiseLow s 16 45 70 v f)
    (hu : v ≤ u) (hd : d ≤ 83/1000) (hf : f ≤ 83/1000)
    (hc : u + 70*(r-s)^2/4 ≤ 1/100) (lo : s ≤ e) (hi : e ≤ r) :
    NoiseLow e 16 45 70 (1/100) (83/1000) := by
  obtain ⟨t, ht, ht', rfl⟩ := between h lo hi
  have up {e d : ℝ} (h : NoiseLow e 16 45 70 u d) (hd : d ≤ 83/1000) :
      NoiseLow e 16 45 70 u (83/1000) := by
    intro n _ hn g
    have pos : 0 ≤ ∑ x, cnt 16 x * g x^2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (cnt_nonneg 16 x) (sq_nonneg _)
    exact (h n hn g).trans (by gcongr)
  exact NoiseLow.mix ht ht' (by norm_num) hc (up a hd) (up (b.mono hu le_rfl) hf)

/-- A second interpolation, this time with constant coefficients for the
two costs in the estimate of the commutator. -/
theorem noise_uniform {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 31/500)
    (n0 : NoiseLow 0 16 45 70 (76/10^6) 0)
    (n1 : NoiseLow (11/500) 16 45 70 (793/10^6) (175101050101/2^44))
    (n2 : NoiseLow (1/25) 16 45 70 (2758/10^6) (592325292834/2^44))
    (n3 : NoiseLow (21/400) 16 45 70 (4717/10^6) (1029606672977/2^44))
    (n4 : NoiseLow (31/500) 16 45 70 (7613/10^6) (1443111501686/2^44)) :
    NoiseLow e 16 45 70 (1/100) (83/1000) := by
  rcases le_total e (11/500) with a | a
  · exact noise_span (by norm_num) n1 n0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he a
  rcases le_total e (1/25) with b | b
  · exact noise_span (by norm_num) n2 n1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b
  rcases le_total e (21/400) with c | c
  · exact noise_span (by norm_num) n3 n2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b c
  · exact noise_span (by norm_num) n4 n3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c he'

/-- In the energy range of interest at most half the sites start a run,
in expectation. -/
private theorem half_runs {G ν d l : ℝ} (hN : 50000 ≤ N)
    (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (ch : ChainLow (1/α-2) (478/10^4))
    (no : NoiseLow (1/α-2) 16 45 70 ν d)
    (hG : G = 478/10^4 + ((16:ℕ)-1:ℝ)*(1/α-2)^2 - d)
    (hg : 0.0234 ≤ G) (hν : 3*ν ≤ G-0.0003) (el : 2*L/α^2 = l) (hl : l ≤ 0.006804)
    {v : Bits N → ℂ} (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v)
    (hs : ∀ x, ¬ negative x → v x = 0) :
    wsq (cnt 16) v ≤ N * sq v / 2 := by
  have n : (50000:ℝ) ≤ N := by exact_mod_cast hN
  have a := runs_eigen (by norm_num) (by omega) (by omega) (by omega) hα ch no hv hs
  rw [← hG, el] at a
  have b : ν*N + 70*l ≤ (G-l)*N/2 := by
    linarith only [mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) N), hl, n]
  apply le_of_mul_le_mul_left _ (show 0 < G-l by linarith only [hg, hl])
  linarith only [a,mul_le_mul_of_nonneg_right b (sq_nonneg' v)]

/-- The two noise estimates give a transfer coefficient of 0.54. -/
theorem transfer_noise {G ν d : ℝ} (hN : 50000 ≤ N)
    (ha : α ∈ Set.Icc (500/1031 : ℝ) (1/2)) (hL : L ≤ 8/10^4)
    (ch : ChainLow (1/α-2) (478/10^4))
    (no : NoiseLow (1/α-2) 16 45 70 ν d)
    (loose : NoiseLow (1/α-2) 16 45 70 (1/100) (83/1000))
    (hG : G = 478/10^4 + ((16:ℕ)-1:ℝ)*(1/α-2)^2 - d)
    (hg : 0.0234 ≤ G) (hν : 3*ν ≤ G-0.0003) (hl : 2*L/α^2 ≤ 0.006804) :
    RunTransfer N α L 16 0.54 := by
  intro v hv hs t ht
  have h2 : 2 < N := by omega
  have hα : α ∈ Set.Ioc (0:ℝ) (1/2) := ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2⟩
  refine transfer_of_dd h2 hv ht fun he => ?_
  have q := dd_weighted (n := cnt 16) (M := charge N α) (w := charge N α *ᵥ v)
    (u := v) (a := 25) (B := 8) (by norm_num) (by norm_num)
    (fun x _ u => charge_row α x u) (fun k => flip_invol (k+1)) (weighted_single (by omega) ha)
  rw [Fintype.card_fin, he] at q
  have b := dd_noise (by omega) hα hs
  have c := half_runs hN hα ch no hG hg hν rfl hl hv hs
  have f := loose N (by omega) (fun x => ‖v x‖)
  rw [show 1+(1/α-2) = 1/α-1 by ring] at f
  change _ ≤ _ + (1/100 : ℝ) * (N * sq v) + 83/1000 * wsq (cnt 16) v at f
  have s := sq_nonneg' v
  have n : (50000:ℝ) ≤ N := by exact_mod_cast hN
  have m := mul_le_mul_of_nonneg_right n s
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) s
  linarith only [(abs_le.mp q).2, (abs_le.mp b).1, f, c, norm_energy h2 hα hv hs,
    mul_le_mul_of_nonneg_right hl s, mul_le_mul_of_nonneg_right hL p, m, p]

end
end Theory.KitaevGap.Ring
