import InsetWaveSides
import InsetExactPoint

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard ZeroRun Coef Ends
noncomputable section


open Galerkin Transfer Ends.Line

variable {p : Setting} {ρ : ℝ} {V u : Series} {c : Row} {k : ℕ}

theorem left_realization (hl : p.l.left = true) :
    p.sheet.s.parts false = p.l.bits 26 26 := by
  funext i
  change Substitution.mk 1 (p.l.ink 26 ((layout 26).val i)) ((p.l.engine 26).col true i) =
    Substitution.mk 1 (p.l.ink 26 ((layout 26).val i)) ((p.l.engine 26).col p.l.left i)
  rw [hl]

theorem right_realization (hr : p.r.left = false) :
    p.sheet.t.parts true = p.r.bits 38 0 := by
  funext i
  change Substitution.mk 1 (p.r.ink 38 ((layout 0).val i)) ((p.r.engine 0).col false i) =
    Substitution.mk 1 (p.r.ink 38 ((layout 0).val i)) ((p.r.engine 0).col p.r.left i)
  rw [hr]

theorem matching_left (hl : p.l.left = true) (s : p.l.Ready) (h : p.l.Visible 26)
    (he : p.l.fee.val = c.η) (hr : p.l.r.val = ρ) (hv : value p.l.v = V) (hu : Stops k u) :
    sideSum (p.sheet.s.parts false) false u =
    sideSum (shiftedList p.model eps.val ρ c.η V) false u := by
  rw [left_realization hl,side_decomp,left_sum s h hl,shift_terms h hl hu,
    shifted_value,he,hr,hv]
  rfl

theorem matching_right (hl : p.r.left = false) (s : p.r.Ready) (h : p.r.Visible 38)
    (hr : p.r.r.val = ρ) (hv : value p.r.v = V) (hu : Stops k u) :
    sideSum (p.sheet.t.parts true) true u =
      sideSum (rightList eps.val ρ V) true u := by
  rw [right_realization hl,right_all s h hl hu,hr,hv]

theorem matched (b : p.Basic) (s : p.l.Ready) (t : p.r.Ready)
    (h : p.l.Visible 26) (j : p.r.Visible 38)
    (he : p.l.fee.val = c.η) (hr : p.l.r.val = ρ) (hq : p.r.r.val = ρ)
    (hv : value p.l.v = V) (hw : value p.r.v = V) :
    p.Display ρ c V := by
  have hp : ρ ≠ 0 := hr ▸ p.l.r_pos.ne'
  have ht : eps.val = 12943/100000 := by norm_num [eps,val]
  intro n u hu hs
  have hh := weighted_stop hu ρ
  have hb := Ends.displayed p.model hp eps.val c V hu hs
  rw [boundaryAct,← matching_left b.left s h he hr hv hh,← matching_right b.right t j hq hw hh,ht] at hb
  exact hb

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
