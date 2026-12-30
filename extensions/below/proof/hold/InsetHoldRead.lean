import InsetHoldTest

/-!
# Extracting the storage matrix
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Hold
open Ends Ends.Line Matrix Minor Board
open Guard (Rows)
noncomputable section
variable {I : Type} [Fintype I] {p : Frame I} {g : Hold} {A : Bool → Rows} {n : ℕ}

theorem Checked.read (h : g.Checked A n) (i : ℕ) (hi : i < n) :
    (((((clipped n (2^238) g.P i = true ∧ checkRaw n radius g.Q i = true) ∧
      checkRaw n radius g.D i = true) ∧ checkRaw n radius g.E i = true) ∧
      checkRaw n radius (g.X false) i = true) ∧ checkRaw n radius (g.X true) i = true) ∧
      symmetricRow n (g.store n) i = true := by
  simpa only [Hold.input,Bool.and_eq_true] using h.input i hi

theorem Checked.sp (h : g.Checked A n) : Fits n n (g.store n) :=
  clipped_fit (fun _ hi => (h.read _ hi).1.1.1.1.1.1)
theorem Checked.sq (h : g.Checked A n) : Fits n n (g.tailCost n) :=
  fit_slab (fun _ hi => (h.read _ hi).1.1.1.1.1.2)
theorem Checked.sd (h : g.Checked A n) : Fits n n (g.first n) :=
  fit_slab (fun _ hi => (h.read _ hi).1.1.1.1.2)
theorem Checked.se (h : g.Checked A n) : Fits n n (g.last n) :=
  fit_slab (fun _ hi => (h.read _ hi).1.1.1.2)
theorem Checked.sx (h : g.Checked A n) (d : Bool) : Fits n n (g.step n d) := by
  cases d
  · exact fit_slab (fun _ hi => (h.read _ hi).1.1.2)
  · exact fit_slab (fun _ hi => (h.read _ hi).1.2)

def matrix (g : Hold) (p : Frame I) := (g.store p.n).mat p p scale

theorem Checked.sym (h : g.Checked A p.n) : (g.matrix p)ᵀ = g.matrix p :=
  symmetric p _ _ (fun _ hi => (h.read _ hi).2)

theorem Checked.pure (h : g.Checked A p.n) :
    Near p p (g.store p.n) scale (g.matrix p) 0 := Near.pure h.sp scale_pos

theorem Checked.diagBound (h : g.Checked A p.n) (i : I) :
    g.matrix p i i ≤ (128:ℝ)^2 := by
  have he := clipped_box (p := p) (q := p) (fun j hj => (h.read j hj).1.1.1.1.1.1)
    (by decide) (by decide) i i
  exact (le_abs_self _).trans (he.trans (by norm_num [scale]))

theorem Checked.reserve [DecidableEq I] (h : g.Checked A p.n) (hp : p.n ≤ 128) :
    (g.matrix p).PosSemidef := by
  have hm : p.n ≤ 4096 := by omega
  exact (from_factor h.pure h.sd hm h.sym (by norm_num) (Storage.factor_range hm) h.initial).psd

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Hold
