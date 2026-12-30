import InsetLineParts

/-!
# Resolving the orientation of the adjacent bits

The two occurrences of a reversed suffix account for the different
sign at the right. The contribution where the ends touch is separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K L H G : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {n : ℕ} {u : Series} {e : ℝ} {a : Basis I} {b : Basis J}

theorem low_scaled (t : ℝ) (p : Series) :
    lowEnd (t • p) = t • lowEnd p := by
  rw [lowEnd,lowEnd,high_smul,smul_sub]

theorem letter_reflect (w : Word) : reflected (letter w) = letter w.reverse := by
  funext v
  have h : w = v.reverse ↔ w.reverse = v := by
    constructor
    · intro e; rw [e,List.reverse_reverse]
    · intro e; rw [← e,List.reverse_reverse]
  simp only [reflected,letter_apply,h]

theorem rev_left (a : Basis I) (i : I) :
    reflected (a.col true i) = a.col false i := by rw [a.mirror_col,twice]

theorem rev_pulse (b : Basis J) (j : J) (e : ℝ) :
    shocks b false e j = reflected (grade (charge e (b.col false j))) := by
  change reflected (grade (charge e (reflected (b.col true j)))) = _
  rw [rev_left]

theorem rev_rim (b : Basis J) (j : J) :
    rim b false true j = reflected (toggle (b.col false j)) ⋆ᵣ letter [true] := by
  change reflected (toggle (reflected (b.col true j))) ⋆ᵣ _ = _
  rw [rev_left]

theorem rev_ext (b : Basis J) (j : J) :
    ext b true j = reflected (letter [true] ⋆ᵣ b.col false j) := by
  rw [Tree.reflected_mul,letter_reflect,ext,b.mirror_col]
  rfl

theorem turned_bit (hu : Stops n u) (hb : b.Valid) (p f : Series) (j l : J) :
    segment false p (letter [true] ⋆ᵣ b.col false l) f
      (letter [true] ⋆ᵣ grade (toggle (b.col false j))) u u =
    -(b.tag j * segment false (ext b true l) (reflected p) (rim b false true j)
      (reflected f) (reflected u) (reflected u)) := by
  rw [← segment_flip hu hu,← rev_ext,Tree.reflected_mul,letter_reflect,
    show grade (toggle (b.col false j)) = _ from pure_toggle (hb.pure false j)]
  have hs (c : ℝ) (q : Series) : reflected (c • q) = c • reflected q := rfl
  rw [hs,Inset.smul_mul,seg_scale hu.mirror,rev_rim,List.reverse_singleton,_root_.neg_mul]

namespace SideData
variable {s : SideData I K H} {t : SideData J L G}

omit [Fintype K] in
theorem bit_left (s : SideData I K H) (b : Basis J) (hu : Stops n u)
    (ha : s.base.Valid) (z : Bool) (i k : I × J) :
    leftBit z (s.base.col true k.1) (b.col false k.2)
      (lowEnd (grade (s.base.col true i.1))) (b.col false i.2) u u =
    if z then 0 else bits b s true u i k := by
  cases z
  · simp only [leftBit,Bool.false_eq_true,↓reduceIte,
      show grade (s.base.col true i.1) = _ from ha.pure true _,low_scaled,
      Inset.smul_mul,seg_scale hu,bits,bitTerm,ext,rim,band]
  · rfl

omit [Fintype L] in
theorem bit_right (a : Basis I) (t : SideData J L G) (hu : Stops n u)
    (hb : t.base.Valid) (z : Bool) (i k : I × J) :
    rightBit z (a.col true k.1) (t.base.col false k.2) (a.col true i.1)
      (grade (toggle (t.base.col false i.2))) u u =
    -(if z then 0 else bits a t false (reflected u) i.swap k.swap) := by
  cases z
  · simpa only [rev_left,rightBit,bits,bitTerm,Bool.false_eq_true,↓reduceIte,Prod.fst_swap,Prod.snd_swap] using turned_bit hu hb (a.col true k.1) (a.col true i.1) i.2 k.2
  · simp [rightBit]

def adjacent (a : Basis I) (b : Basis J) (u : Series) (i k : I × J) :=
  2 * segment true (a.col true k.1) (b.col false k.2)
    (highEnd (grade (a.col true i.1))) (toggle (b.col false i.2)) u u

omit [Fintype K] [Fintype L] in
theorem charge_parts (hu : Stops n u) (ha : s.base.Valid) (hb : t.base.Valid)
    (z : Bool) (i k : I × J) :
    outerCharge e 1 s.base t.base u (z,i,k) =
      segment z (s.base.col true k.1) (t.base.col false k.2)
        (shocks s.base true e i.1) (t.base.col false i.2) u u +
      segment z (t.base.col true k.2) (s.base.col false k.1)
        (shocks t.base false e i.2) (s.base.col false i.1) (reflected u) (reflected u) -
      (if z then 0 else 2 * bits t.base s true u i k) -
      (if z then 0 else 2 * bits s.base t false (reflected u) i.swap k.swap) +
      adjacent s.base t.base u i k := by
  have h := segment_flip hu hu z (s.base.col true k.1) (t.base.col false k.2)
    (s.base.col true i.1) (grade (charge e (t.base.col false i.2)))
  rw [← t.base.mirror_col,rev_left,rev_left,← rev_pulse] at h
  simp only [outerCharge,localCharge,bit_left s t.base hu ha,bit_right s.base t hu hb,
    ← h,adjacent]
  have eq : shocks s.base true e i.1 = plus e (s.base.col true i.1) := rfl
  rw [eq]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
