import InsetSpurParts

/-!
# The three occupied rows in the unsummed cost, and the two signed rows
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

include h hd in
theorem Parts.facing :
    Near (level x m) s (a.facing x m s.n d) scale
      (bundle fun t => x.model.side.facing (T t)) (1/2^139) := by
  have hf := h.weight.put_lift (x.small.loc_front x.aux x.a.left) (by norm_num)
  have hr := hd.put_lift (x.small.loc_rear x.aux x.a.left) (by norm_num)
  have hp := h.coeff.put_lift (x.small.loc_low x.aux x.a.left) (by norm_num)
  have he := (hf.add hr).sub hp
  rw [Lamp.bundle_add,Lamp.bundle_sub] at he
  exact he.widen (by norm_num)

include h in
theorem Parts.atBit (b v : Bool) (hg : x.a.left ∨ b) :
    Near (level x m) s (a.atBit x m s.n b v) scale
      (bundle fun t => x.model.side.atBit (T t) b v) (1/2^188) := by
  have hs := (h.edge v).tint x.model.a x.a.s.odd (fun _ => rfl)
  simp only [signed_times] at hs
  exact hs.put_lift (x.small.loc_edge x.aux x.a.left b hg) (by norm_num)

include h hd in
theorem Parts.strip :
    Near (level x m) s (a.strip x m s.n d) scale
      (bundle fun t => x.model.side.stripCost (T t) x.a.left) (1/2^139+1/2^185) := by
  have hf := h.facing hd
  unfold Spur.strip SideData.stripCost
  by_cases hl : x.a.left
  · simp only [ite_eq_left hl]
    have hc := (h.atBit false true (Or.inl hl)).add
      (h.atBit true false (Or.inl hl))
    have he := hf.sub (hc.mult 2)
    rw [Int.cast_ofNat] at he
    erw [Lamp.bundle_add,bundle_scale,Lamp.bundle_sub] at he
    exact he.widen (by norm_num)
  · simp only [ite_eq_right hl]
    have he := hf.sub ((h.atBit true true (Or.inr rfl)).mult 2)
    rw [Int.cast_ofNat] at he
    erw [bundle_scale,Lamp.bundle_sub] at he
    exact he.widen (by norm_num)

include h in
theorem Parts.initial :
    Near (level x m) s (start x m s.n a.E) scale
      (bundle fun t => x.R.lowᵀ * (x.model.side.vac * (T t).x)) (1/2^188) :=
  h.vac.put_lift (x.small.loc_low x.aux x.a.left) (by norm_num)

include h in
theorem Parts.vacDir :
    Near (level x m) s (a.vac x m s.n) scale
      (bundle fun t => x.model.side.vacDir (T t)) (1/2^186) := by
  have hl := (h.step false).put_lift (x.small.loc_ap x.aux x.a.left false) (by norm_num)
  have hr := (h.step true).put_lift (x.small.loc_ap x.aux x.a.left true) (by norm_num)
  have he := (h.initial.sub hl).sub hr
  rw [Lamp.bundle_sub,Lamp.bundle_sub] at he
  exact he.widen (by norm_num)

end Spur
end
end Theory.KitaevCut.Inset.Machine.Iron
