import CascadeBinary

/-!
# Two finite tests with a rising integer allowance
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open scoped Classical

theorem from_sample (ht : 0 < t) (hk : Ready n k t) {m : ℕ} (hh : (m:ℝ) < excess n k t) :
    ∃ i ≤ 2*k, Loss n k m i := by
  apply detect ht
  rw [excess,lt_div_iff₀ hk.1] at hh
  rw [Drift.signal]
  linarith only [hh]

theorem samples (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, ∃ i ∈ range (n+1),
      high n k rootLimit lastLimit (allowance m n) i := by
  filter_upwards [binary_count hp fail m] with n hn
  filter_upwards [hn] with k hk
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hk
  exact ⟨i,Finset.mem_filter.mp hi⟩

theorem integers (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, ∃ i ≤ 2*k, Loss n k (allowance m n) i := by
  filter_upwards [samples hp fail m,eventually_gt_atTop 0] with n hn hn'
  filter_upwards [hn,grid_ready hn'] with k hk hr
  obtain ⟨i,hi,hx,_,he⟩ := hk
  exact from_sample (rootLimit_mem.1.trans_lt hx) (hr i hi) he

theorem single_grid (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n : ℕ in atTop, ∃ᶠ k in atTop, ∀ i ∈ range (n+1),
      rootLimit < point n i → point n i < lastLimit → excess n k (point n i) ≤ allowance m n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,he⟩ := (test.and_eventually (samples hp h m)).exists
  obtain ⟨k,hk,i,hi,hx,hy,hf⟩ := (hn.and_eventually he).exists
  exact hf.not_ge (hk i hi hx hy)

theorem single_integer (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n : ℕ in atTop, ∃ᶠ k in atTop, ∀ i ≤ 2*k, ¬ Loss n k (allowance m n) i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,he⟩ := (test.and_eventually (integers hp h m)).exists
  obtain ⟨k,hk,i,hi,hf⟩ := (hn.and_eventually he).exists
  exact hk i hi hf

end
end Theory.KitaevCut.Cascade
