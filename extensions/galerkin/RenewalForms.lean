import RenewalOverlap

/-!
# From two form tests to the inverse estimates

All multiplier inequalities in this file are on finitely supported
inputs. The test operator and the right multiplier act on the full
weighted space. An odd input is allowed the entire squared norm of
its image as a penalty.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
noncomputable section

structure Multiplier (r : ℝ) (Φ : Series → Series) : Prop extends Tests r Φ where
  stay : ∀ {u}, Weighted r u → Weighted r (Φ u)
  sym : ∀ {u v}, Weighted r u → Weighted r v → pair r (Φ u) v = pair r u (Φ v)

/-- For each finite even input u, y is the left multiplier and v the
auxiliary derivative applied to u. -/
def EvenForm (e r : ℝ) (W : Series) (a : Row) (Φ U : Series → Series) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → Step u →
    ∃ y v : Series, Weighted r y ∧ Weighted r v ∧
      AtMost r (a.d * amp r u) (Φ u-U y) ∧
      AtMost r (a.K * amp r u) (v-derivG e W u) ∧
      a.g * amp r u ^ 2 ≤ pair r (Φ u) v - a.η * pair r (Φ u) y

/-- The odd auxiliary derivative applied to u is denoted v. -/
def OddForm (r C : ℝ) (a : Row) (Φ : Series → Series) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → grade u = -u →
    ∃ v : Series, AtMost r (C * J j * amp r u) v ∧
      a.g * amp r u ^ 2 ≤ pair r (Φ u) v + amp r (Φ u) ^ 2

variable {e r C M : ℝ} {Φ U : Series → Series} {W : Series} {a : Row}

theorem even (hr : 1 < r) (hm : 0 < a.m) (hp : a.m < a.P)
    (ha : Ready a M) (hs : Multiplier r Φ) (hu : Metric r a.m a.P U)
    (he : EvenForm e r W a Φ U) : Even e r M W Φ := by
  intro j u h c su pu bh eq
  by_cases zu : u = 0
  · rw [zu]
    exact AtMost.zero r (mul_nonneg ha.inv.le bh.nonneg)
  obtain ⟨y,v,wy,wv,bo,bd,hv⟩ := he su pu
  have wu := su.weighted r
  have hr0 : 0 ≤ r := by linarith
  have wa : Weighted r (derivG e W u) := by
    have hx := wsub hr0 wv bd.weighted
    rwa [sub_sub_cancel] at hx
  have wz := hs.stay wu
  have hn : Φ u ≠ 0 := by
    intro hz
    have hv0 : ∀ f, pair r (Φ u) f = 0 := by intro f; simp [hz, pair, coord]
    rw [hv0,hv0] at hv
    have hpos := mul_pos ha.positive (pow_pos (amp_pos hr wu zu) 2)
    linarith
  have ht : pair r (Φ u) (derivG e W u) ≤ amp r (Φ u) * c := by
    have h1 := pair_zero r su pu eq
    rw [← hs.sym wu (bh.weighted.add wa hr0), pair_add wz bh.weighted wa] at h1
    linarith [(abs_le.mp (pair_abs (amp_ball wz) bh)).1]
  have hd := pair_bound (amp_ball wz) bd
  rw [pair_sub wz wv wa] at hd
  apply (amp_ball wu).enlarge
  exact ha.even (amp_pos hr wz hn) (hu.overlap hr0 hm hp wy wz bo) hv (by linarith) ht

theorem odd (hr : 1 < r) (hg : 0 < a.g) (hc : 0 ≤ C) (ho : OddForm r C a Φ) :
    Odd r ((C+1)/a.g+1) Φ := by
  intro j u b su hu hb
  obtain ⟨v,bv,hv⟩ := ho su hu
  have hp := (amp_nonneg r (Φ u))
  have hle := pow_le_pow_left₀ hp (amp_le hb) 2
  have hn := J_pos j
  have hl := hb.nonneg
  by_cases hz : u = 0
  · rw [hz]
    exact AtMost.zero r (by positivity)
  have wu := su.weighted r
  apply (amp_ball wu).enlarge
  apply odd_cost hg (amp_pos hr wu hz) (J_one j) hc hl
  linarith [pair_bound hb bv]

end
end Theory.KitaevCut.Renewal.Galerkin
