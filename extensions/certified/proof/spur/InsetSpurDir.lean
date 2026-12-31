import InsetSpurFace

/-!
# Verification of the first and last linear load directions
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Ends.Line.Rim
open Guard (Rows)
noncomputable section

namespace Spur
variable {N : Type} [Fintype N] {s : Frame N} {m : ℕ} {a : Spur} {x : Arch}
    {d : Relay} {X : Rows} {z : Bool → Rows} {T : N → Line.Triple (Fin x.n) (Fin m)}

variable (h : a.Parts x m s T)
    (hd : Near (lastLevel x m) s (slab s.n d.F) scale
      (bundle fun t => x.model.Tᵀ * (T t).x) (1/2^202))

theorem weight_bound (hw : x.weight ≤ 100000) : |x.beta| ≤ 1 := by
  unfold Arch.beta
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast hw

theorem scale_beta (x : Arch) : ((x.weight:ℤ):ℝ)/(100000:ℕ) = x.beta := by
  simp [Arch.beta]

include h hd in
theorem Parts.first (hl : x.a.left = true) (hw : x.weight ≤ 100000) :
    Near (level x m) s (a.first x m s.n d) (scale*100000)
      (bundle fun t => x.model.side.firstDir (T t) x.Z x.beta ((x.a.tax:ℝ)/100000)) (3/2^140) := by
  have hn : 0 < (100000:ℕ) := by decide
  have hs : Near (level x m) s (a.strip x m s.n d) scale
      (bundle fun t => x.model.side.stripCost (T t) true) (1/2^139+1/2^185) := by
    rw [← hl]
    exact h.strip hd
  have hh := h.extra.put_lift (x.small.loc_low x.aux x.a.left) (by norm_num)
  have hc := (hs.add (h.vacDir.mult 4)).promote hn
  have he := (hc.sub (hh.smul x.weight hn)).sub (h.initial.smul x.a.tax hn)
  have h9 : ((x.a.tax:ℤ):ℝ)/(100000:ℕ) = (x.a.tax:ℝ)/100000 := by simp
  rw [h9,scale_beta,Int.cast_ofNat] at he
  erw [bundle_scale,Lamp.bundle_add,bundle_scale,Lamp.bundle_sub,bundle_scale,Lamp.bundle_sub] at he
  apply he.widen
  have htax : |(x.a.tax:ℝ)/100000| ≤ 1 := by
    unfold Rotor.tax
    split <;> norm_num
  have hv := weight_bound hw
  norm_num
  linarith

include h hd in
theorem Parts.last (hl : x.a.left = false) (hw : x.weight ≤ 100000) :
    Near (level x m) s (a.last x m s.n d) (scale*100000)
      (bundle fun t => x.model.side.lastDir (T t) x.beta) (3/2^140) := by
  have hn : 0 < (100000:ℕ) := by decide
  have hs : Near (level x m) s (a.strip x m s.n d) scale
      (bundle fun t => x.model.side.stripCost (T t) false) (1/2^139+1/2^185) := by
    rw [← hl]
    exact h.strip hd
  have hh := h.weight.put_lift (x.small.loc_low x.aux x.a.left) (by norm_num)
  have he := (hh.smul x.weight hn).add (hs.promote hn)
  rw [scale_beta] at he
  erw [bundle_scale,Lamp.bundle_add] at he
  apply he.widen
  have hv := weight_bound hw
  norm_num
  linarith

def direction (x : Arch) (c : Line.Triple (Fin x.n) (Fin m)) :=
  if x.a.left then x.model.side.firstDir c x.Z x.beta ((x.a.tax:ℝ)/100000)
  else x.model.side.lastDir c x.beta

include h hd in
theorem Parts.ready (g : a.Checked x m s.n d X z) (hw : x.weight ≤ 100000) :
    Near (level x m) s (slab s.n a.F) scale (bundle fun t => direction x (T t)) (1/2^138) := by
  have hu : Near (level x m) s (a.raw x m s.n d) (scale*100000)
      (bundle fun t => direction x (T t)) (3/2^140) := by
    unfold direction Spur.raw
    by_cases hb : x.a.left
    · simp only [ite_eq_left hb]
      exact h.first hd hb hw
    · simp only [ite_eq_right hb]
      exact h.last hd (Bool.eq_false_iff.mpr hb) hw
  have hh := g.rows
  simp only [produce,Bool.and_eq_true] at hh
  exact (hu.snap_to (clipped_fit (fun i hi => (hh i hi).1)) scale_pos
    (by decide : 0 < (100000:ℕ)) (by decide : 0 < (2^58:ℕ)) (by decide)
    g.safe (fun i hi => (hh i hi).2)).widen (by norm_num [scale])

end Spur
end
end Theory.KitaevCut.Inset.Machine.Iron
