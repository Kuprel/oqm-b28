import RenewalMargin

/-!
# Operators built from elementary end substitutions

A uniform envelope estimate and linearity at radii in an open
neighborhood imply a finite first moment. We record the closure
properties needed for adding operators and composing them.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Filter Topology
noncomputable section

def Enveloped (p : ℝ) (u : Series) := ∃ c, 0 ≤ c ∧ Within p c u

structure Acts (p : ℝ) (F : Series → Series) : Prop where
  bound : Control p F
  linear : ∀ {u v} (a : ℝ), Enveloped p u → Enveloped p v → F (u-a • v) = F u-a • F v

def Regular (r : ℝ) (F : Series → Series) := ∀ᶠ p in 𝓝 r, Acts p F

variable {p r : ℝ} {u v : Series} {F H : Series → Series}

theorem enveloped (h : Weighted p u) : Enveloped p u := by
  obtain ⟨c,hc⟩ := h.bounded
  exact ⟨c,hc.nonneg,hc.within⟩

theorem Control.stay (h : Control p F) (hu : Enveloped p u) : Enveloped p (F u) := by
  obtain ⟨K,hk,hh⟩ := h
  obtain ⟨c,hc,hv⟩ := hu
  exact ⟨K*c,mul_nonneg hk hc,hh hc hv⟩

theorem Regular.here (h : Regular r F) : Acts r F := h.self_of_nhds

theorem Regular.linear (h : Regular r F) : LinearOn r F :=
  fun _ hu hv => h.here.linear _ (enveloped hu) (enveloped hv)

theorem Regular.moment (h : Regular r F) (hr : 1 < r) : ∃ D, Moment r D F := by
  have hh : ∀ᶠ p in 𝓝 r, 1 < p ∧ Acts p F := (lt_mem_nhds hr).and h
  obtain ⟨p,hp,hp'⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio r))).exists
  obtain ⟨q,hq,hq'⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi r))).exists
  exact moment_of_control hp.1 hp' hq' hp.2.bound hq.2.bound h.linear

theorem Regular.stay (h : Regular r F) (hr : 1 < r) (hu : Weighted r u) :
    Weighted r (F u) := by
  obtain ⟨D,hd⟩ := h.moment hr
  exact (hd.bound (by linarith) (amp_ball hu)).weighted

theorem Regular.ident (r : ℝ) : Regular r (fun u => u) :=
  Eventually.of_forall fun p => ⟨Control.ident p, fun _ _ _ => rfl⟩

theorem Regular.comp (hf : Regular r F) (hg : Regular r H) :
    Regular r (fun u => F (H u)) := by
  filter_upwards [hf,hg] with p hp hq
  refine ⟨hp.bound.comp hq.bound,?_⟩
  intro u v a hu hv
  rw [hq.linear a hu hv,hp.linear a (hq.bound.stay hu) (hq.bound.stay hv)]

theorem Regular.add (hf : Regular r F) (hg : Regular r H) (hr : 0 < r) :
    Regular r (fun u => F u + H u) := by
  filter_upwards [hf,hg,lt_mem_nhds hr] with p hp hq h0
  refine ⟨hp.bound.add hq.bound (le_of_lt h0),?_⟩
  intro u v a hu hv
  rw [hp.linear a hu hv,hq.linear a hu hv]
  module

theorem Regular.smul (hf : Regular r F) (c : ℝ) : Regular r (fun u => c • F u) := by
  filter_upwards [hf] with p hp
  refine ⟨hp.bound.smul c,?_⟩
  intro u v a hu hv
  rw [hp.linear a hu hv]
  module

theorem Regular.sum {ι : Type} (s : Finset ι) (G : ι → Series → Series) (hr : 0 < r)
    (h : ∀ i ∈ s, Regular r (G i)) : Regular r (fun u => ∑ i ∈ s, G i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.ident r).smul 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj]))) hr

theorem regular_left (hr : 1 < r) (hf : Margin r u) :
    Regular r (fun v => u ⋆ᵣ v) := by
  obtain ⟨s,hs,hw⟩ := hf
  filter_upwards [lt_mem_nhds hr,gt_mem_nhds hs] with t ht hh
  refine ⟨(Control.ident t).left (by linarith : 0 ≤ t) ((Control.ident s).known ht hh hw),?_⟩
  intro f g a _ _
  rw [mul_sub, mul_smul]

theorem regular_right (hr : 1 < r) (hf : Margin r u) :
    Regular r (fun v => v ⋆ᵣ u) := by
  obtain ⟨s,hs,hw⟩ := hf
  filter_upwards [lt_mem_nhds hr,gt_mem_nhds hs] with t ht hh
  refine ⟨(Control.ident t).right (by linarith : 0 ≤ t) ((Control.ident s).known ht hh hw),?_⟩
  intro f g a _ _
  rw [sub_mul, smul_mul]

end
end Theory.KitaevCut.Renewal.Transfer
