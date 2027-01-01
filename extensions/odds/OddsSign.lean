import OddsReference

/-!
# The sign of the signed ground value is unchanged by the explicit fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem meet (hn : 0 < n) (hr : 0 < r) (ht : 0 < t)
    (he : density n t = point n r) (hy : 0 < y) (hz : signed n y = 0)
    (h : r ≤ y ∧ y ≤ t ∨ t ≤ y ∧ y ≤ r) : r = y ∧ t = y := by
  have hf := fixed_zero hy hz
  have hh : r < y ↔ t < y := by
    rw [← reflects hn ht hy,hf,he]
    refine ⟨rising hn hr, fun k => ?_⟩
    rcases lt_trichotomy r y with l|l|l
    · exact l
    · simp [l] at k
    exact ((rising hn hy l).not_ge k.le).elim
  have hl : y < r ↔ y < t := by
    rw [← reflects hn hy ht,hf,he]
    refine ⟨rising hn hy, fun k => ?_⟩
    rcases lt_trichotomy y r with l|l|l
    · exact l
    · simp [l] at k
    exact ((rising hn hr l).not_ge k.le).elim
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨h1.antisymm (le_of_not_gt (fun h => h2.not_gt (hh.mp h))),
      (le_of_not_gt (fun h => h1.not_gt (hl.mpr h))).antisymm h2⟩
  exact ⟨(le_of_not_gt (fun h => h1.not_gt (hl.mp h))).antisymm h2,
    h1.antisymm (le_of_not_gt (fun h => h2.not_gt (hh.mpr h)))⟩

theorem same_sign (hn : 0 < n) (hr : 0 < r) (hu : r < 1) :
    (signed n r < 0 ↔ chosen n (point n r) < 0) ∧
    (0 < signed n r ↔ 0 < chosen n (point n r)) := by
  let t := radiusAt n (point n r)
  have ht : 0 < t := (radius_at hn (within hn hr hu)).1
  have he : density n t = point n r := (radius_at hn (within hn hr hu)).2
  have h1 (ha : signed n r ≤ 0) (hb : 0 ≤ signed n t) :
      signed n r = 0 ∧ signed n t = 0 := by
    obtain ⟨y,hy,hz,h⟩ := cross hn hr ht ha hb
    obtain ⟨h1,h2⟩ := meet hn hr ht he hy hz h
    rw [h1,h2]
    exact ⟨hz,hz⟩
  have h2 (ha : signed n t ≤ 0) (hb : 0 ≤ signed n r) :
      signed n r = 0 ∧ signed n t = 0 := by
    obtain ⟨y,hy,hz,h⟩ := cross hn ht hr ha hb
    obtain ⟨h1,h2⟩ := meet hn hr ht he hy hz h.symm
    rw [h1,h2]
    exact ⟨hz,hz⟩
  change (signed n r < 0 ↔ signed n t < 0) ∧ (0 < signed n r ↔ 0 < signed n t)
  exact ⟨⟨fun h => lt_of_not_ge fun hh => h.ne (h1 h.le hh).1,
    fun h => lt_of_not_ge fun hh => h.ne (h2 h.le hh).2⟩,
    ⟨fun h => lt_of_not_ge fun hh => h.ne' (h2 hh h.le).1,
    fun h => lt_of_not_ge fun hh => h.ne' (h1 hh h.le).2⟩⟩

end
end Theory.KitaevCut.Odds
