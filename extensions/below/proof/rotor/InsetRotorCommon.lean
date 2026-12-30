import InsetRotorReal

/-!
# Bounds and common Gram matrix of the auxiliary realization
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Metal Matrix Board Ends Ends.Line Coef
noncomputable section
variable {a : Rotor} {n m : ℕ} {c : Relay} {f : Motion}
    {b : Low} {z : Shell.Rect} {u : Storage} {g : Hold}

theorem Checked.strong (h : a.Checked f c n (88+m)) (hg : g.Checked c.B (88+m))
    (hm : 88+m ≤ 128) : Strong (a.engine m) :=
  hg.energy (p := layout m) hm h.trans

theorem Checked.common (h : a.Checked f c n (88+m)) (hc : c.Checked n (88+m) 1)
    (ha : b.Checked a.s z n u c) (hn : n ≤ 40) (hm : 88+m ≤ 128)
    (hs : Strong (a.s.basis n)) (ht : Strong (a.engine m)) :
    Near ((Frame.ord n).times (layout m)) Frame.single (slab 1 c.X) scale
      (bundle fun _ => gram (a.s.basis n) (a.engine m)) (1/2^167) := by
  have hn' : n ≤ 128 := by omega
  exact hc.common (p := Frame.ord n) (q := layout m)
    ⟨hn',hm,show 0 < 88+m by omega,ha.trans,h.trans⟩ hn hs ht (h.drive hc)

theorem Checked.origin (h : a.Checked f c n (88+m)) (i : Keys m) :
    (a.engine m).tag i * (a.engine m).initial i () = (a.engine m).initial i () := by
  have hh := ((h.atStart _ ((layout m).bound i)).2)
  have he := Coef.tagged hh
  rw [show polarity false = 1 by rfl,one_mul] at he
  exact he

theorem Checked.step (h : a.Checked f c n (88+m)) (d : Bool) (i j : Keys m) :
    (a.engine m).tag i * (a.engine m).trans d i j =
      sign [d] * (a.engine m).tag j * (a.engine m).trans d i j := by
  have he := Coef.tagged (((h.atStep d _ ((layout m).bound i)).2 _ ((layout m).bound j)).2)
  rw [polarity_flip,show polarity d = sign [d] by cases d <;> rfl] at he
  exact he

theorem Checked.reversal (h : a.Checked f c n (88+m)) (i : Fin n) (j : Keys m) :
    (a.s.basis n).tag i * a.T n m i j =
      -(a.engine m).tag j * a.T n m i j := by
  have he := Coef.tagged (((h.atRead i i.isLt).2 _ ((layout m).bound j)).1.2)
  have ht (b : Bool) : polarity (!b) = -polarity b := by cases b <;> norm_num [polarity]
  rw [ht] at he
  exact he

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
