import ZoomLocal

/-!
# A strictly local condition sufficient for a single transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Up (n k : ℕ) (a b : ℝ) : Prop :=
  ∃ i : ℕ, a * (2*k:ℕ) ≤ (i:ℝ)+1 ∧ (i:ℝ)+2 ≤ b * (2*k:ℕ) ∧ Spike n k i ∧ Increase n k i

def Safe (a b : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ᶠ k in atTop, ¬ Up n (2*k) a b

theorem excludes (hg : Persistent a b) (hs : Safe a b) : False := by
  obtain ⟨n,hn,ht⟩ := (hs.and_eventually hg).exists
  obtain ⟨k,hk,hc⟩ := (hn.and_eventually ht).exists
  exact hk hc.spike

theorem local_test (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ r : ℝ, rootLimit < r → r ≤ lastLimit → Transition r →
      ∃ a b : ℝ, a < rate r ∧ rate r < b ∧ Safe a b) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨r,hl,hu,ht,hc⟩ := exists_center hp he
  obtain ⟨a,b,ha,hb,hs⟩ := h r hl hu ht
  exact excludes (hc _ _ ha hb) hs

theorem rate_mono {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : rate x < rate y := by
  have hy := hx.trans_lt h
  rw [rate,rate,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rate_upper (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    rate lastLimit = 2-4*p := by
  rw [first_zero_eq hp,rate]
  have hz := rootLimit_mem.1.trans rootLimit_le_lastLimit
  field_simp
  ring

theorem fixed (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (ha : a ≤ rate rootLimit) (hb : 2-4*p < b) (hs : Safe a b) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply local_test hp
  intro r hr hl _
  refine ⟨a,b,ha.trans_lt (rate_mono rootLimit_mem.1 hr),?_,hs⟩
  rw [← rate_upper hp] at hb
  rcases hl.eq_or_lt with h|h
  · exact h.symm ▸ hb
  exact (rate_mono (rootLimit_mem.1.trans hr.le) h).trans hb

theorem comparisons (h : ∃ᶠ n in atTop, ∃ᶠ k in atTop, ∀ i : ℕ,
    a * (4*k:ℕ) ≤ (i:ℝ)+1 → (i:ℝ)+2 ≤ b * (4*k:ℕ) → ¬ Increase n (2*k) i) :
    Safe a b := by
  apply h.mono
  intro n hn
  apply hn.mono
  rintro k hk ⟨i,hi,hj,_,hg⟩
  rw [show 4*k = 2*(2*k) by omega] at hk
  exact hk i hi hj hg

end
end Theory.KitaevCut.Zoom
