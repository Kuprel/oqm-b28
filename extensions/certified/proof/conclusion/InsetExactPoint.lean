import InsetExactDisplay
import InsetFirmEnd0
import InsetFirmEnd1
import InsetGainComplete
import InsetStoreComplete
import InsetLineEstimate

/-!
# The pointwise inequalities for the two radii
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7900
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Galerkin Transfer Ends.Automata
noncomputable section
namespace Setting

def model (p : Setting) : Ends.Model I J :=
  ⟨⟨p.a,p.b,0,0,0,0,p.U,0,0,0,0⟩,p.Y,p.C⟩

def Display (p : Setting) (r : ℝ) (c : Row) (V : Series) :=
  p.model.Displays (12943/100000) r c V (p.sheet.s.parts false) (p.sheet.t.parts true)

variable {p : Setting} {r : ℝ} {c : Row} {W V : Series}

theorem Known.complete (h : p.Known) : p.model.Complete where
  left := h.low.valid
  right := h.upper.valid
  first := h.low.sym
  second := h.upper.sym
  a := h.front.stable
  b := h.back.stable
  main := h.ready.main
  cross := rfl

theorem Known.estimate (h : p.Known) (w : p.sheet.Tests) (l : p.model.Linked c)
    (g : c.g = ((p.l.tax:ℝ)/100000)*c.m) (hr : 1 < r) (hd : p.Display r c V) :
    Bank.Estimate p.model (12943/100000) r c V := by
  intro j u hu hs
  have he : r ≠ 0 := by linarith
  have ht : Pure 1 u := by simp [Ends.Pure,hs.even]
  rw [h.complete.transfer he (h.frontStable.system p.b h.back.stable false)
    (h.backStable.system p.a h.front.stable true) hd (n := depth j) hu hs,g]
  exact h.ready.estimate w h.frontStable h.backStable h.opposite l.lower he hu ht hs.empty

theorem Known.endpoint (h : p.Known) (w : p.sheet.Tests) (l : p.model.Linked c)
    (g : c.g = ((p.l.tax:ℝ)/100000)*c.m) (hr : 1 < r) (hd : p.Display r c V)
    (hm : SmallChange (12943/100000) r c.K W V) :
    Tree.End (12943/100000) r W c (p.model.action r) (p.model.right r) :=
  l.reach hr hm.sound (h.estimate w l g hr hd)

open Fields

theorem Known.linked (h : p.Known) (D : Shell.Data) (q : Row)
    (v : Ends.Project.Quality D.model q.m q.P)
    (hd : D.right = p.r.s) (hm : q.m = c.m) (hp : q.P = c.P)
    (ha : 0 < c.m) (hb : c.m < c.P) (hc : c.d = 0) : p.model.Linked c := by
  have he : Ends.Stores (D.right.basis 38 |>.side false)
      (D.right.weighted 38 - q.m • Ends.unitForm (D.right.basis 38).read) := v.below
  have hg : Ends.Stores (D.right.basis 38 |>.side false)
      (q.P • Ends.unitForm (D.right.basis 38).read - D.right.weighted 38) := v.above
  rw [hd,hm] at he
  rw [hd,hp] at hg
  exact ⟨h.complete,ha,hb,hc,he,hg⟩

theorem low_link : cfg0.model.Linked WindowCertified.low :=
  known0.linked Shell.input0 WindowCertified.low Vault.quality0 rfl rfl rfl
    (by norm_num [WindowCertified.low]) (by norm_num [WindowCertified.low]) rfl

theorem high_link : cfg1.model.Linked WindowCertified.high :=
  known1.linked Shell.input1 WindowCertified.high Vault.quality1 rfl rfl rfl
    (by norm_num [WindowCertified.high]) (by norm_num [WindowCertified.high]) rfl

theorem high_odd : OddForm 1.0125 0 WindowCertified.high (cfg1.model.action 1.0125).act :=
  Machine.Odd.linked_form high_link (by norm_num) Machine.Odd.short_controls
    (Machine.Odd.shell_rule known1.low) (Machine.Odd.shell_rule known1.upper)
    (by norm_num [WindowCertified.high])

end Setting
end
end Theory.KitaevCut.Inset.Machine.Iron
