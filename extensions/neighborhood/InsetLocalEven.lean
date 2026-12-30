import InsetLocalVariation
import InsetLocalCharge
import InsetDirectSolve

/-!
# Stability of the finite even form under perturbations of the charge
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

variable {Φ U : Series → Series} {W F : Series} {c : Row} {M D : ℝ}

def perturbed (c : Row) (d k : ℝ) : Row := { c with g := c.g-d, K := c.K+k }

def PairBound (r M : ℝ) (Φ : Series → Series) :=
  ∀ {j : ℕ} {u : Series}, Short j u → Step u →
    |pair r (Φ u) (plus 1 u) - pair r (Φ u) (plus 0 u)| ≤ M * amp r u ^ 2

theorem move_form (hr : 1 < r) (h : EvenForm e r W c Φ U) (hm : Multiplier r Φ)
    (hp : PairBound r M Φ)
    (hd : ∀ {u : Series}, Weighted r u → AtMost r (D * amp r u)
      (Galerkin.remainder (e+t) (W+t • F) u - Galerkin.remainder e W u)) :
    EvenForm (e+t) r (W+t • F) (perturbed c (|t| * M) D) Φ U := by
  intro j u hu hs
  obtain ⟨y,v,hy,hv,h1,h2,h3⟩ := h hu hs
  have h0 : 0 ≤ r := by linarith
  have hw := hu.weighted r
  have hz := hm.stay hw
  have stop : Stops (depth j) u := hu
  have w0 := (stop.plus 0).weighted r
  have w1 := (stop.plus 1).weighted r
  have wd := wsub h0 w1 w0
  refine ⟨y,v + t • (plus 1 u - plus 0 u),hy,hv.add (wd.smul t) h0,h1,?_,?_⟩
  · have p := at_sub h2 (hd hw) h0
    change AtMost r ((c.K+D) * amp r u) _
    rw [_root_.add_mul]
    convert p using 1
    simp only [Galerkin.remainder,plus_affine e t]
    module
  · rw [pair_add hz hv (wd.smul t),pair_scale,pair_sub hz w1 w0]
    have hq := mul_le_mul_of_nonneg_left (hp hu hs) (abs_nonneg t)
    rw [← abs_mul] at hq
    change (c.g - |t| * M) * amp r u ^ 2 ≤ _ - c.η * _
    linarith [(abs_le.mp hq).1]

theorem move_odd (h : OddForm r 0 c Φ) (hM : 0 ≤ M) (D : ℝ) :
    OddForm r 0 (perturbed c M D) Φ := by
  intro j u hu hg
  obtain ⟨v,hv,ho⟩ := h hu hg
  refine ⟨v,hv,le_trans ?_ ho⟩
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hM) (sq_nonneg _)

def Strict (c : Row) (N : ℝ) := c.cost N ^ 2 < 4*(c.η/c.P)*c.mu

theorem move_ready {N : ℝ} (h : Ready c N) (hs : Strict c N) (M : ℝ)
    {L : ℝ → ℝ} (hL : Continuous L) (h0 : L 0 = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Ready (perturbed c (|t| * M) (L t)) N := by
  let a := fun t : ℝ => perturbed c (|t| * M) (L t)
  have h1 : Continuous (fun t => (a t).g) := by simp only [a,perturbed];fun_prop
  have h2 : Continuous (fun t => (a t).cost N ^ 2) := by
    simp only [a,perturbed,Row.cost];fun_prop
  have h3 : Continuous (fun t => 4*((a t).η/(a t).P)*(a t).mu) := by
    simp only [a,perturbed,Row.mu];fun_prop
  have ha : a 0 = c := by simp [a,perturbed,h0]
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (a t).g :=
    h1.continuousAt.eventually (lt_mem_nhds (by simpa [ha] using h.positive))
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), (a t).cost N ^ 2 < 4*((a t).η/(a t).P)*(a t).mu :=
    h2.continuousAt.eventually_lt h3.continuousAt (by simpa only [ha,Strict] using hs)
  filter_upwards [hg,hh] with t ht hu using ⟨h.inv,h.top,h.eta,ht,hu.le⟩

end
end Theory.KitaevCut.Inset.Neighborhood
