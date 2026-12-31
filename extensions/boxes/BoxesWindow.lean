import BoxesEnergy

/-!
# Small adjacent boxes suffice for the interval
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open PathGap

def width (n : ℕ) := 2 * (trials n + 1) / 25

def Window (n : ℕ) := Local n (trials n) (width n)

theorem window_bound (hl : 23/50 ≤ p) (hr : p ≤ 1/2) (n : ℕ) :
    Central.index n p ≤ width n := by
  have he := Central.index_left n (show 0 ≤ 1-2*p by linarith)
  have hh := mul_le_mul_of_nonneg_left (show 1-2*p ≤ 2/25 by linarith)
    (show 0 ≤ 2*(steps n:ℝ)+1 by positivity)
  have hb : (Central.focus n (1-2*p):ℝ)*25 ≤ 2*(2*(steps n:ℝ)+1) := by
    linarith only [he,hh]
  rw [width,Nat.le_div_iff_mul_le (by decide : 0 < 25),trials,Central.index]
  exact_mod_cast hb

def Ratio (n i j : ℕ) : Prop :=
  (trials n).choose i ^ 2 * entry n (trials n) j j ≤
  (trials n).choose j ^ 2 * entry n (trials n) i i

theorem Window.ratio (h : Window n) (hi : i ≤ j) (hj : j ≤ width n) :
    Ratio n i j := Local.corners h |>.ratio hi hj

theorem zero_of_ratios (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Icc α (1/2:ℝ))
    (h : ∀ m : ℕ, ∃ n ≥ m, Ratio n (Central.index n β) (Central.index n α)) :
    densityE β = 0 := by
  apply (pass_iff ⟨ha.1.trans hb.1,hb.2⟩).mpr
  intro m
  obtain ⟨n,hn,ht⟩ := h m
  have hj := trials_ge (Central.index_lt n (Central.transform_mem ha)).le
  exact ⟨n,hn,(pass_of_zero ha hz n).down hj ht⟩

theorem single_of_window (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 23/50 ≤ p) (h : ∀ m : ℕ, ∃ n ≥ m, Window n) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  refine zero_of_ratios ⟨by linarith,hp.1.1.2⟩ hp.1.2 ha ?_
  intro m
  obtain ⟨n,hn,ht⟩ := h m
  exact ⟨n,hn,ht.ratio (Central.index_anti _ ha.1) (window_bound hl hp.1.1.2 _)⟩

theorem forced_reversal (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Icc α (1/2:ℝ)) (n : ℕ)
    (ht : 13 ≤ ((n+3:ℕ):ℝ)*densityE β) :
    ¬ Ratio n (Central.index n β) (Central.index n α) := by
  intro hr
  have hj := trials_ge (Central.index_lt n (Central.transform_mem ha)).le
  exact ((Pass.down (pass_of_zero ha hz n) hj hr).bound ⟨ha.1.trans hb.1,hb.2⟩).not_ge ht

end
end Theory.KitaevPauli.Ring.Boxes
