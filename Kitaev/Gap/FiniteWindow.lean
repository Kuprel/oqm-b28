import Kitaev.Gap.RunNoise

/-!
# Excluding an energy interval by checking its two endpoints

Keep the stronger of the two run-count bounds when interpolating.
Use an affine upper bound for the inverse square root in the spectral
estimate. The two remaining factors vary in opposite directions, so their
product is bounded below by the smaller of the two endpoint products.
-/

set_option autoImplicit false
namespace Theory.KitaevGap.Ring
open KitaevPauli
noncomputable section

/-- Interpolate the two actual count constants before paying the quadratic loss. -/
theorem count_interpolate {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 31/500)
    (h0 : TwoLow 0 16 45 40 (975/1000))
    (h1 : TwoLow (7/200) 16 45 40 (975/1000))
    (h2 : TwoLow (31/500) 16 45 40 (9078/10000)) :
    TwoLow e 16 45 40 (9078/10000) := by
  rcases le_total e (7/200) with h | h
  · exact two_between (by norm_num) (by norm_num) h1 h0 (by norm_num) he h
  obtain ⟨t, ht, ht', rfl⟩ := between (by norm_num : (7:ℝ)/200 < 31/500) h he'
  intro N _ hN f
  have a := mul_le_mul_of_nonneg_left (h2 N hN f) (sub_nonneg.mpr ht')
  have b := mul_le_mul_of_nonneg_left (h1 N hN f) ht
  have m := EF_mix (31/500) (7/200) t f
  have s : 0 ≤ (N:ℝ) * ∑ x, f x^2 := by positivity
  have loss : 40*(t*(1-t)*(31/500-7/200)^2) ≤ t*(975/1000-9078/10000) := by
    nlinarith [sq_nonneg t]
  linarith only [a,b,m,mul_le_mul_of_nonneg_right loss s]

private theorem opposite {t a b u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : a ≤ b) (g : v ≤ u) :
    (1-t)*(a*u) + t*(b*v) ≤ ((1-t)*a + t*b)*((1-t)*u + t*v) := by
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') ht)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g))
  linarith only [h0]

/-- Rational endpoint tests. The four numbers are the energy endpoints
`a,b` and upper bounds `u,v` for the square-root loss at those endpoints. -/
structure GapWindow (M : ℕ) (δ a b u v : ℝ) : Prop where
  sites : 50000 ≤ M
  width : b-a = δ
  pos : 0 < a
  order : a < b
  small : b ≤ 8/10^4
  nonneg : 0 ≤ v
  rev : v ≤ u
  prod : a*u ≤ b*v
  left : 0.27 ≤ M*(a*u)*u
  right : 0.27 ≤ M*(b*v)*v
  floor : 2/3 ≤ 0.90779-u
  low : 0.0154 + 1/(M:ℝ) < (0.0234-8.504*a)*(0.90779-u)
  high : 0.0154 + 1/(M:ℝ) < (0.0234-8.504*b)*(0.90779-v)

variable {M N : ℕ} {δ a b u v L G ν l : ℝ}

/-- Move the two endpoint tests to a point inside the interval. -/
theorem GapWindow.interior (w : GapWindow M δ a b u v) (hN : M ≤ N) (ha : a ≤ L) (hb : L ≤ b) :
    ∃ R : ℝ, √(0.54/(2*L*N)) ≤ R ∧ 2/3 ≤ 0.90779-R ∧
      0.0154 + 1/(M:ℝ) < (0.0234-8.504*L)*(0.90779-R) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 50000) (w.sites.trans hN))
  have hl := w.pos.trans_le ha
  obtain ⟨t, ht, ht', he⟩ := between w.order ha hb
  let R := (1-t)*v + t*u
  have hr : 0 ≤ R := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') w.nonneg)
    (mul_nonneg ht (w.nonneg.trans w.rev))
  have hle : R ≤ u := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left w.rev (sub_nonneg.mpr ht')]
  refine ⟨R, Real.sqrt_le_iff.mpr ⟨hr, (div_le_iff₀ (by positivity)).mpr ?_⟩,
    by linarith only [w.floor, hle], ?_⟩
  · have j := opposite ht ht' w.rev w.order.le
    have k := opposite ht ht' w.rev w.prod
    have q : (1-t)*(b*v)*v + t*(a*u)*u ≤ L*R^2 := by
      rw [he]
      have j' : (1-t)*(b*v)+t*(a*u) ≤ ((1-t)*b+t*a)*R := by
        unfold R
        linarith only [j]
      unfold R at *
      linarith only [mul_le_mul_of_nonneg_right j' hr, k]
    have hmn : (M:ℝ) ≤ N := by exact_mod_cast hN
    have q' := (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) M)).trans
      (mul_le_mul_of_nonneg_left hmn (by positivity))
    linarith only [q',mul_le_mul_of_nonneg_left w.right (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left w.left ht]
  · have j := opposite ht ht' (show 0.0234-8.504*b ≤ 0.0234-8.504*a by linarith [w.order])
      (show 0.90779-u ≤ 0.90779-v by linarith [w.rev])
    have h : 0.0154 + 1/(M:ℝ) < (1-t)*((0.0234-8.504*b)*(0.90779-v)) +
        t*((0.0234-8.504*a)*(0.90779-u)) := by
      rcases ht.eq_or_lt with h | h
      · rw [← h]; simpa using w.high
      linarith only [mul_le_mul_of_nonneg_left w.high.le (sub_nonneg.mpr ht'),
        mul_lt_mul_of_pos_left w.low h]
    rw [he]
    unfold R
    linarith only [j,h]

private theorem GapWindow.exclude (w : GapWindow M δ a b u v) (hN : M ≤ N)
    (ha : a ≤ L) (hb : L ≤ b) (hg : 0.0234 ≤ G) (hν : 3*ν ≤ G-0.0003)
    (hl : l ≤ 8.504*L) :
    ¬ (G-l)*(0.9078-40*l/N-√(0.54/(2*L*N))) ≤ 2*(ν+70*l/N) := by
  obtain ⟨R, hr, ht, h⟩ := w.interior hN ha hb
  have n : (50000:ℝ) ≤ N := by exact_mod_cast w.sites.trans hN
  have hn : (0:ℝ) < N := by linarith
  have hx : l/N ≤ 14/10^8 := (div_le_iff₀ hn).mpr (by linarith only [hl,hb,w.small,n])
  have hx' : 140*(l/N) ≤ 1/(M:ℝ) := by
    rw [← mul_div_assoc]
    refine le_trans (b := 1/(N:ℝ))
      (div_le_div_of_nonneg_right (by linarith only [hl,hb,w.small]) hn.le) ?_
    exact one_div_le_one_div_of_le
      (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 50000) w.sites))
      (by exact_mod_cast hN)
  have p := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hg)
  have q : (G-8.504*L)*(0.90779-R) ≤ (G-l)*(0.9078-40*l/N-√(0.54/(2*L*N))) := by
    apply mul_le_mul (by linarith only [hl]) _ (by linarith only [ht])
      (by linarith only [hl,hg,hb,w.small])
    rw [mul_div_assoc]
    linarith only [hr,hx]
  intro he
  rw [mul_div_assoc (70:ℝ)] at he
  linarith only [q,h,p,hν,he,hx']

/-- Apply a window to the ring. All numerical hypotheses are supplied
by the original chain and ring certificates. -/
theorem GapWindow.gap (w : GapWindow M δ a b u v)
    (chains : ∀ e, 0 < e → e ≤ 31/500 → ChainLow e (478/10^4))
    (noise : ∀ {e : ℝ}, 0 ≤ e → e ≤ 31/500 →
      ∃ ν d, NoiseLow e 16 45 70 ν d ∧ d ≤ 15*e^2 + 244/10^4 ∧ d + 3*ν ≤ 15*e^2 + 475/10^4)
    (uniform : ∀ {e : ℝ}, 0 ≤ e → e ≤ 31/500 → NoiseLow e 16 45 70 (1/100) (83/1000))
    (count : ∀ {e : ℝ}, 0 ≤ e → e ≤ 31/500 → TwoLow e 16 45 40 (9078/10000))
    [NeZero N] (hN : M ≤ N) : ∀ α ∈ Set.Icc (500/1031 : ℝ) (1/2), Separated N α δ := by
  have hN' := w.sites.trans hN
  rw [← w.width]
  refine gap_of_window (by omega) (by norm_num) (by norm_num) w.pos.le
    (by linarith [w.order,w.small]) w.order fun α hα E lo hi ev => ?_
  have a0 : 0 < α := lt_of_lt_of_le (by norm_num) hα.1
  have hE := w.pos.trans lo
  have i1 : 1/α ≤ 1031/500 := by
    have := one_div_le_one_div_of_le (by norm_num) hα.1
    norm_num at this ⊢
    exact this
  have e0 : 0 ≤ 1/α-2 := by
    have := one_div_le_one_div_of_le a0 hα.2
    norm_num at this ⊢
    linarith
  have e1 : 1/α-2 ≤ 31/500 := by linarith
  have ch : ChainLow (1/α-2) (478/10^4) := by
    rcases e0.lt_or_eq with h | h
    · exact chains _ h e1
    · rw [← h]
      exact ChainLow.zero (by norm_num) chains
  obtain ⟨ν, d, no, hd, hν⟩ := noise e0 e1
  have hl : 2*E/α^2 ≤ 8.504*E := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i1 2) hE.le
    calc
      _ = 2*(E*(1/α)^2) := by field_simp
      _ ≤ _ := by linarith only [h,hE]
  let g := 478/10^4 + ((16:ℕ)-1:ℝ)*(1/α-2)^2 - d
  have hg : 0.0234 ≤ g := by unfold g; push_cast; linarith only [hd]
  have hn : 3*ν ≤ g-0.0003 := by unfold g; push_cast; linarith only [hν]
  refine w.exclude hN lo.le hi hg hn hl ?_
  rw [show (0.9078 : ℝ) = 9078/10000 by norm_num]
  exact window_of_transfer (by norm_num) (by omega) (by omega) (by omega) ⟨a0,hα.2⟩
    ch no (count e0 e1) le_rfl ev hE (by norm_num)
    (transfer_noise hN' hα (hi.trans w.small) ch no (uniform e0 e1)
      (G := g) rfl hg hn (by linarith only [hl,hi,w.small]))
    (by linarith only [hg,hl,hi,w.small])

/-- Each entry gives a site cutoff and an explicit lower bound for the gap. -/
def gapSchedule (M : ℕ) (δ : ℝ) : Prop :=
  (M = 50000 ∧ δ = 0.00037) ∨
  (M = 100000 ∧ δ = 0.00054) ∨
  (M = 150000 ∧ δ = 0.0006) ∨
  (M = 300000 ∧ δ = 0.00065) ∨
  (M = 1000000 ∧ δ = 0.0007) ∨
  (M = 10000000 ∧ δ = 0.00074) ∨
  (M = 10^8 ∧ δ = 0.00075) ∨
  (M = 10^9 ∧ δ = 0.000754)

/-- Every test is rational, including the bounds on both square roots. -/
theorem windows (h : gapSchedule M δ) : ∃ a b u v, GapWindow M δ a b u v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0.00012, 0.00049, 0.212133, 0.104979, by constructor <;> norm_num⟩
  · exact ⟨0.00005, 0.00059, 0.23238, 0.067649, by constructor <;> norm_num⟩
  · exact ⟨0.000031, 0.000631, 0.240966, 0.05341, by constructor <;> norm_num⟩
  · exact ⟨0.00002, 0.00067, 0.212133, 0.036651, by constructor <;> norm_num⟩
  · exact ⟨0.00001, 0.00071, 0.164317, 0.019501, by constructor <;> norm_num⟩
  · exact ⟨0.000002, 0.000742, 0.11619, 0.006033, by constructor <;> norm_num⟩
  · exact ⟨0.000001, 0.000751, 0.051962, 0.001897, by constructor <;> norm_num⟩
  · exact ⟨0.000001, 0.000755, 0.016432, 0.000599, by constructor <;> norm_num⟩

end
end Theory.KitaevGap.Ring
