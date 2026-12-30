import RenewalControl

/-!
# Absolute envelopes imply continuity on length truncations

The tails tend to zero uniformly at any smaller radius. This will
let us pass from the single input layer inequality to a full kernel
estimate without assuming that the operator is already bounded at
the radius of interest.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Newton Finset Filter Topology
noncomputable section

variable {p r c : ℝ} {u : Series} {F : Series → Series}

theorem LinearOn.zero (h : LinearOn r F) : F 0 = 0 := by
  have h0 := (AtMost.zero r (le_refl (0:ℝ))).weighted
  simpa using h 1 h0 h0

theorem LinearOn.add (h : LinearOn r F) {v : Series} (hu : Weighted r u) (hv : Weighted r v) :
    F (u+v) = F u+F v := by simpa using h (-1) hu hv

theorem LinearOn.sub (h : LinearOn r F) {v : Series} (hu : Weighted r u) (hv : Weighted r v) :
    F (u-v) = F u-F v := by simpa using h 1 hu hv

def headSum (u : Series) (S : Finset ℕ) := ∑ n ∈ S, single n u

theorem headSum_apply (S : Finset ℕ) (u : Series) (w : Word) :
    headSum u S w = if w.length ∈ S then u w else 0 := by
  simp [headSum, Finset.sum_apply, single]

theorem LinearOn.head (h : LinearOn r F) (hr : 0 ≤ r) (u : Series) (S : Finset ℕ) :
    Weighted r (headSum u S) ∧ F (headSum u S) = ∑ n ∈ S, F (single n u) := by
  induction S using Finset.induction_on with
  | empty => simp [headSum,h.zero, (AtMost.zero r (le_refl (0:ℝ))).weighted]
  | @insert i s hi ih =>
    have hw := single_weighted r i u
    rw [show headSum u (insert i s) = single i u + headSum u s from sum_insert hi]
    exact ⟨hw.add ih.1 hr, by rw [h.add hw ih.1, ih.2, sum_insert hi]⟩

theorem tail_envelope (hp : 1 < p) (hr : p < r) (h : Within r c u) (hc : 0 ≤ c)
    (j : ℕ) : Within p ((p/r)^j*c) (u-headSum u (range j)) := by
  have p0 : 0 < p := by linarith
  have r0 := p0.trans hr
  have ht := (div_lt_one r0).mpr hr
  intro n
  by_cases hn : n < j
  · have hh : layer n (u-headSum u (range j)) = 0 := by
      funext w
      simp [layer,headSum_apply,hn]
    simp only [size,mass,hh,Pi.zero_apply]
    simp
    positivity
  · have hh : layer n (u-headSum u (range j)) = layer n u := by
      funext w
      simp [layer,headSum_apply,hn]
    have eq : size n (u-headSum u (range j)) = size n u := by simp only [size,mass,hh]
    have hq : 0 ≤ p/r := by positivity
    rw [eq]
    calc
      _ = (p/r)^n * (r^n*size n u) := by rw [div_pow]; field_simp
      _ ≤ (p/r)^n * c := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hq _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq ht.le (le_of_not_gt hn)) hc

theorem truncation (hp : 1 < p) (hr : p < r) (h : Control p F) (hl : LinearOn r F)
    (hu : Weighted r u) :
    Tendsto (fun j => F (headSum u (range j))) atTop (𝓝 (F u)) := by
  have p0 : 0 < p := by linarith
  have r0 := p0.trans hr
  have ht := (div_lt_one r0).mpr hr
  obtain ⟨c,hc⟩ := hu.bounded
  obtain ⟨K,hk,hk'⟩ := h
  rw [tendsto_pi_nhds]
  intro w
  have hx : Tendsto (fun j : ℕ => K*((p/r)^j*c)*(p⁻¹)^w.length) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ht).mul_const c).const_mul K).mul_const
      ((p⁻¹)^w.length)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hx
  have hh := hk' (mul_nonneg (pow_nonneg (by positivity) _) hc.nonneg)
    (tail_envelope hp hr hc.within hc.nonneg j)
  rw [hl.sub hu (hl.head r0.le u _).1] at hh
  rw [dist_comm, Real.dist_eq]
  exact (coeff_bound (F u-F (headSum u (range j))) w).trans (hh.size_le hp _)

end
end Theory.KitaevCut.Renewal.Transfer
