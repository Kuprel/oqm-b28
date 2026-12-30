import InsetLocalEven

/-!
# Preserving both inverse estimates on a real neighborhood
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

open KitaevLimit Set
variable {W F : Series} {c : Row} {Φ : Series → Series} {N : ℝ}

def StablePair (r : ℝ) (Φ : Series → Series) :=
  ∃ M : ℝ, 0 ≤ M ∧ PairBound r M Φ

theorem endpoints (h : Endpoint e r W c Φ)
    (hp : StablePair r Φ) (hr : 1 < r) (hw : Margin r W) (hf : Margin r F)
    (hc : Ready c N) (hs : Strict c N) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ c' : Row, Ready c' N ∧
      Endpoint (e+t) r (W+t • F) c' Φ ∧ (OddForm r 0 c Φ → OddForm r 0 c' Φ) := by
  obtain ⟨U,hU,hv⟩ := h.form
  obtain ⟨M,hM,hm⟩ := hp
  obtain ⟨L,hL,h0,hl⟩ := variation_bound hr hw hf e
  filter_upwards [move_ready hc hs M hL h0] with t ht
  exact ⟨_,ht,⟨h.low,h.gap,h.action,(hw.line hf hr t).changes hr (e+t),U,hU,move_form hr hv h.action hm (hl t)⟩,
    fun ho => move_odd ho (mul_nonneg (abs_nonneg _) hM) (L t)⟩

theorem upper_solve (h : Endpoint e r W c Φ) (hr : 1 < r) (ha : Ready c N)
    (he : e ∈ Icc (0:ℝ) 1) (hp : grade W = W) (hw : Weighted r W)
    (hO : OddForm r 0 c Φ) (hS : ∃ D, Moment r D Φ) : SolvesAt e r N W := by
  obtain ⟨_,hf⟩ := h.changes
  obtain ⟨_,hs⟩ := hS
  exact onto hr hp hw h.action.toTests (linear_growth hr he hf) (h.even hr ha)
    (hs.locality (by linarith)) (Galerkin.odd hr ha.positive le_rfl hO)

def direction : Series := (1/2:ℝ) • empty

theorem direction_margin (r : ℝ) : Margin r direction := by
  have h : Short 0 empty := by
    intro w hw
    cases w with
    | nil => simp [depth] at hw
    | cons => rfl
  exact mul_margin ⟨r+1,by linarith,h.weighted _⟩ _

theorem direction_empty (h : W [] = e/2) (t : ℝ) :
    (W+t • direction) [] = (e+t)/2 := by
  simp [direction,h,empty]
  ring

theorem direction_even (h : grade W = W) (t : ℝ) :
    grade (W+t • direction) = W+t • direction := by
  rw [grade_add,h,grade_smul,direction,grade_smul,grade_empty]

theorem range_near (h : e ∈ Ioo (0.08:ℝ) 0.13) :
    ∀ᶠ t : ℝ in 𝓝 0, e+t ∈ Icc (0.08:ℝ) 0.13 := by
  have hc : Continuous fun t : ℝ => e+t := by fun_prop
  exact hc.continuousAt.eventually
    (Icc_mem_nhds (by simpa using h.1) (by simpa using h.2))

theorem residual_near {R K : ℝ} (hw : Margin 1.0125 W)
    (he : e ∈ Icc (0:ℝ) 1) (hh : AtMost 1.0125 R (G e W))
    (hR : K*N*2.415*32*R < 0.268) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ D : ℝ,
      AtMost 1.0125 D (G (e+t) (W+t • direction)) ∧ K*N*2.415*32*D ≤ 0.268 := by
  obtain ⟨L,hL,h0,hl⟩ := residual_bound (by norm_num) hw (direction_margin _) he hh
  have hc : Continuous fun t => K*N*2.415*32*L t := by fun_prop
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), K*N*2.415*32*L t < 0.268 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [h0] using hR))
  filter_upwards [hv] with t ht using ⟨_,hl t,ht.le⟩

end
end Theory.KitaevCut.Inset.Neighborhood
