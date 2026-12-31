import ZoomSearch
import RiseTotal
import Interval98Bracket

/-!
# A necessary range of width less than 0.067 for the adjacent pair
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem numeric_lower : 98/1049 ≤ rate rootLimit := by
  have h := Theory.KitaevCut.Count.Interval98.limit_lower
  have hz := rootLimit_mem.1
  rw [rate,le_div_iff₀ (by linarith)]
  linarith

theorem numeric_upper (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    rate lastLimit < 7973/50000 := by
  have h := Theory.SpinRise.covered.zero_gt hp.1.1.1 hp.1.2
  rw [rate_upper hp]
  linarith only [h]

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ r : ℝ, Transition r ∧ 98/1049 < rate r ∧ rate r < 7973/50000 ∧
      ∀ a b : ℝ, a < rate r → rate r < b →
      ∀ᶠ n in atTop, ∀ᶠ k in atTop, Up n (2*k) a b := by
  obtain ⟨r,hl,hu,ht,hc⟩ := exists_center hp h
  refine ⟨r,ht,numeric_lower.trans_lt (rate_mono rootLimit_mem.1 hl),?_,?_⟩
  · rcases hu.eq_or_lt with he|he
    · rw [he];exact numeric_upper hp
    exact (rate_mono (rootLimit_mem.1.trans hl.le) he).trans (numeric_upper hp)
  intro a b ha hb
  filter_upwards [hc _ _ ha hb] with n hn
  filter_upwards [hn] with k hk
  exact hk.spike

def Window (k i : ℕ) : Prop :=
  98*(4*k) ≤ 1049*(i+1) ∧ 50000*(i+2) ≤ 7973*(4*k)

theorem window_iff (k i : ℕ) :
    Window k i ↔ 98/1049 * ((4*k:ℕ):ℝ) ≤ (i:ℝ)+1 ∧
      (i:ℝ)+2 ≤ 7973/50000 * ((4*k:ℕ):ℝ) := by
  rw [Window,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by norm_num),
    le_div_iff₀ (by norm_num),mul_comm _ (1049:ℝ),mul_comm _ (50000:ℝ)]
  exact_mod_cast Iff.rfl

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, ∃ᶠ k in atTop, ∀ i : ℕ, Window k i → ¬ Increase n (2*k) i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  refine fixed hp numeric_lower ((rate_upper hp) ▸ numeric_upper hp) (comparisons ?_)
  apply h.mono
  intro n hn
  apply hn.mono
  intro k hk i ha hb
  exact hk i ((window_iff k i).mpr ⟨ha,hb⟩)

end
end Theory.KitaevCut.Zoom
