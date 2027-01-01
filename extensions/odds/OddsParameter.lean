import OddsRead

/-!
# Each prescribed coupling has an exact test using a single walk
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

/-- The count comparison at all sufficiently large lengths, at each cut. -/
def test (n : ℕ) (r : ℝ) :=
  ∀ᶠ k in atTop, initial n k (indexAt (point n r) k) < nextHome n k (indexAt (point n r) k)

theorem all_pass (hr : 0 < r) (hu : r < 1) (hz : bulk r = 0) (hn : 0 < n) :
    test n r := by
  have hs := (same_sign hn hr hu).1.mp (negative hr hz n)
  exact at_negative hn (within hn hr hu) hs tendsto_id (approximation (point_pos hn hr))

theorem eventually_pos (hr : 0 < r) (hu : r < 1) (hz : bulk r ≠ 0) :
    ∀ᶠ n in atTop, 0 < signed n r := by
  obtain ⟨m,hm⟩ := not_forall.mp (mt (zero_iff_negative hr hu).mpr hz)
  have h : 0 ≤ signed m r := le_of_not_gt fun h => hm ⟨_,_,mode_good hr m,h⟩
  filter_upwards [eventually_gt_atTop m] with n hn
  exact h.trans_lt (increases hr hn)

theorem all_fail (hr : 0 < r) (hu : r < 1) (hz : bulk r ≠ 0) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      nextHome n k (indexAt (point n r) k) < initial n k (indexAt (point n r) k) := by
  filter_upwards [eventually_pos hr hu hz,eventually_gt_atTop 0] with n hs hn
  exact at_positive hn (within hn hr hu) ((same_sign hn hr hu).2.mp hs) tendsto_id
    (approximation (point_pos hn hr))

theorem exact_iff (hr : 0 < r) (hu : r < 1) :
    bulk r = 0 ↔ ∃ᶠ n in atTop, ∃ᶠ k in atTop,
      initial n k (indexAt (point n r) k) ≤ nextHome n k (indexAt (point n r) k) := by
  constructor
  · intro hz
    refine Eventually.frequently ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ((all_pass hr hu hz hn).mono (fun _ h => h.le)).frequently
  intro h
  by_contra hz
  obtain ⟨n,hh,hf⟩ := (h.and_eventually (all_fail hr hu hz)).exists
  obtain ⟨k,hk,hk'⟩ := (hh.and_eventually hf).exists
  exact hk.not_gt hk'

theorem exact_all (hr : 0 < r) (hu : r < 1) :
    bulk r = 0 ↔ ∀ n : ℕ, 0 < n → test n r := by
  refine ⟨fun hz _ hn => all_pass hr hu hz hn,fun h => (exact_iff hr hu).mpr ?_⟩
  exact ((eventually_gt_atTop 0).mono (fun n hn => ((h n hn).mono
    (fun _ hh => hh.le)).frequently)).frequently

end
end Theory.KitaevCut.Odds
