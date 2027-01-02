import ReboundGeometric

/-! A total variation bound uniform over all sets of times. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Rebound
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open LightWalk Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q α β : ℝ}

theorem event_sandwich {f g : ℕ → ℝ} (A : Set ℕ)
    (hf : HasSum f 1) (hg : HasSum g (1-d)) (hp : ∀ k, g k ≤ f k) :
    0 ≤ (∑' k, A.indicator f k) - ∑' k, A.indicator g k ∧
    (∑' k, A.indicator f k) - ∑' k, A.indicator g k ≤ d := by
  have he := hf.sub hg
  rw [show (1:ℝ)-(1-d)=d by ring] at he
  rw [← (hf.summable.indicator A).tsum_sub (hg.summable.indicator A),
    ← Set.indicator_sub]
  refine ⟨tsum_nonneg (Set.indicator_nonneg (fun i _ => sub_nonneg.mpr (hp i))),?_⟩
  refine le_trans ?_ he.tsum_eq.le
  refine (he.summable.indicator A).tsum_le_tsum ?_ he.summable
  intro i
  by_cases h : i ∈ A
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact sub_nonneg.mpr (hp i)

theorem variation (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (A : Set ℕ) :
    |(∑' k, A.indicator (dropAt (parameter α) n) k) -
      ∑' k, A.indicator (geom (parameter α)) k| ≤ error (parameter α) n := by
  have hs := parameter_pos ha
  have h1 := event_sandwich A (probability ha n) (minor_sum hs n) (minor_le_drop hs.le n)
  have h2 := event_sandwich A (geom_sum hs) (minor_sum hs n) (minor_le_geom hs.le n)
  exact abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩

end
end Theory.KitaevPauli.Ring.Rebound
