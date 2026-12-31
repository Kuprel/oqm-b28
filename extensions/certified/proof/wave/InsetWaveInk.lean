import InsetWaveMarks

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard ZeroRun Coef Ends
noncomputable section


open Ends.Line
variable (a : Rotor) (n m : ℕ)

def ink (j : ℕ) : Series :=
  ∑ i : Fin n, (a.read i j).val • (a.s.basis n).col true i

theorem feed_eq (k : Keys m) : feed (a.s.basis n) (a.T n m) k = a.ink n ((layout m).val k) := rfl

theorem ink_mid (i : S) : a.ink n i = 0 := by
  simp [ink,read,i.isLt]

theorem ink_84 : a.ink n 84 = 0 := by
  norm_num [ink,read]

theorem at_one (k : Fin n) (v : Coef) :
    (∑ i : Fin n, (valAt k.val i v).val • (a.s.basis n).col true i) =
      v.val • (a.s.basis n).col true k := by
  have h (i : Fin n) : (valAt k.val i v).val = if i = k then v.val else 0 := by
    simp [valAt,← Fin.ext_iff,apply_ite Coef.val]
  simp [h,ite_smul]

theorem ink_extra (i : Fin n) :
    a.ink n (88 + i.val) =
      ∑ j : Fin n, (-a.fee.val * a.s.weighted n j i) • (a.s.basis n).col true j := by
  unfold ink
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 88 ≤ 88 + i.val := by omega
  simp only [read,show ¬88 + i.val < 83 by omega, show 88+i.val ≠ 83 by omega,
    show 88+i.val ≠ 85 by omega,show 88+i.val ≠ 86 by omega,show 88+i.val ≠ 87 by omega,
    show ¬88+i.val < 88 by omega,ite_false,Nat.add_sub_cancel_left,val_times]
  congr 1
  norm_num [Shell.Side.weighted,val,neg_div]

namespace Visible
variable {a n} (h : a.Visible n)
include h

theorem ink_83 :
    a.ink n 83 = (-(signL a.left:ℝ) * eps.val) • zeroStrip a.r.val := by
  have e := a.at_one n h.zs ((int (-signL a.left)).times eps)
  simp only [h.strip_col,val_times,val_int,Int.cast_neg] at e
  exact e

theorem ink_85 :
    a.ink n 85 = (signL a.left:ℝ) • empty := by
  have e := a.at_one n h.v0 (int (signL a.left))
  simp only [h.empty_col,val_int] at e
  exact e

omit h in
theorem ink_86_left (hl : a.left = true) : a.ink n 86 = 0 := by
  norm_num [ink,read,hl]

theorem ink_86_right (hl : a.left = false) : a.ink n 86 = (-2:ℝ) • y := by
  have e := a.at_one n h.v1 (int (-2))
  simp only [h.single_col,val_int,Int.cast_neg,Int.cast_ofNat] at e
  unfold ink
  have hh (i : Fin n) : a.read i 86 = valAt h.v1.val i (int (-2)) := by norm_num [read,hl,v1]
  simp only [hh,e]

theorem ink_87 :
    a.ink n 87 = (signL a.left * (eps.val * a.r.val⁻¹)) • (zeroStrip a.r.val ⋆ᵣ y) +
      if a.left then 0 else (2 * a.r.val⁻¹) • y := by
  have p := a.at_one n h.zy ((int (signL a.left)).times (eps.times a.reci))
  have q := a.at_one n h.v1 ((int 2).times a.reci)
  unfold ink
  have he (i : Fin n) :
      a.read i 87 = (valAt h.zy.val i ((int (signL a.left)).times (eps.times a.reci))).plus
        (if a.left then int 0 else valAt h.v1.val i ((int 2).times a.reci)) := rfl
  simp only [he,val_plus,add_smul,Finset.sum_add_distrib,p,h.final_col,val_times,val_int,reci_val]
  congr 1
  split
  · simp
  · rw [q,h.single_col,val_times,val_int,reci_val,Int.cast_ofNat]
end Visible

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
