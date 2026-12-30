import InsetLineOrient

/-!
# The expansion of the action on nonempty even words

Parity removes the vacuum product. The two directional contributions
use the same function of their inputs after transposing their indices
and reversing the word.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K L H G : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {n : ℕ} {u : Series} {e : ℝ} {a : Basis I} {b : Basis J}

theorem input_root (hu : Stops n u) (hv : Pure 1 u) (ha : a.Valid) (hb : b.Valid) :
    Sector a.tag b.tag 1 (cut a b u []) := by
  intro i j nz
  have hh : along n u (a.col true i ⋆ᵣ b.col false j) ≠ 0 := by
    rw [← middle_root hu]
    exact nz
  exact (hv.agree ((ha.pure true i).conv (hb.pure false j)) n hh).symm

theorem nonzero_tag (p : Series) {s : ℝ} (h : Pure s p) (h0 : p [] ≠ 0) : s = 1 := by
  have he := h.at_word []
  rw [sign] at he
  exact mul_right_cancel₀ h0 he.symm

theorem vacuum_zero (hu : Stops n u) (hv : Pure 1 u) (ha : a.Valid) (hb : b.Valid)
    {T C : Joint I J} (ht : switch a.tag b.tag T) (hc : switch a.tag b.tag C) :
    collectPairs T C (tileRoot a b u) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨z,i,k⟩ _
  by_cases h : amount T C (z,i,k) = 0
  · rw [h]; ring
  have hm : a.tag k.1 * b.tag k.2 * a.tag i.1 * b.tag i.2 = -1 := by
    cases z
    · exact ht i k h
    · exact hc i k h
  have hn : tileRoot a b u (z,i,k) = 0 := by
    by_contra n0
    change a.col true i.1 [] *
      (middleOf (a.col true k.1) (b.col false k.2) u [] * b.col false i.2 []) ≠ 0 at n0
    have hi := left_ne_zero_of_mul n0
    have hj := right_ne_zero_of_mul (right_ne_zero_of_mul n0)
    have hk := left_ne_zero_of_mul (right_ne_zero_of_mul n0)
    rw [input_root hu hv ha hb k.1 k.2 hk,nonzero_tag _ (ha.pure true i.1) hi,
      nonzero_tag _ (hb.pure false i.2) hj] at hm
    norm_num at hm
  rw [hn]; ring

namespace SideData

variable {s : SideData I K H} {t : SideData J L G}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable (hs : s.Stable) (ht : t.Stable)

theorem total_branches (hu : Stops n u) (ha : s.base.Valid) (hb : t.base.Valid)
    (z : Bool) (i k : I × J) :
    outerCharge e 1 s.base t.base u (z,i,k) +
        atEnds (hs.system t.base ht.base false) (ht.system s.base hs.base true) u u (z,i,k) =
      s.lane t.base true e z u i k +
      t.lane s.base false e z (reflected u) i.swap k.swap + adjacent s.base t.base u i k := by
  rw [charge_parts (s := s) (t := t) hu ha hb]
  simp only [atEnds,Realization.atLeft,Realization.atRight,Stable.system,parts,id_eq,
    one_mul,lane,body,Prod.fst_swap,Prod.snd_swap,rev_left,← Basis.mirror_col]
  abel

def ordered (s : SideData I K H) (t : SideData J L G)
    (e : ℝ) (u : Series) (z : Bool) (D : Joint I J) :=
  weigh D (s.lane t.base true e z u) + weigh (sw D) (t.lane s.base false e z (reflected u)) +
    weigh D (adjacent s.base t.base u)

theorem branches (hu : Stops n u) (ha : s.base.Valid) (hb : t.base.Valid)
    (z : Bool) (D : Joint I J) :
    weigh D (fun i k => outerCharge e 1 s.base t.base u (z,i,k) +
      atEnds (hs.system t.base ht.base false) (ht.system s.base hs.base true) u u (z,i,k)) =
      s.ordered t e u z D := by
  simp only [total_branches hs ht hu ha hb]
  rw [weigh_add,weigh_add,weigh_swap]
  rfl

theorem expand (hu : Stops n u) (hv : Pure 1 u) (ha : s.base.Valid) (hb : t.base.Valid)
    {T C : Joint I J} (hm : switch s.base.tag t.base.tag T) (hc : switch s.base.tag t.base.tag C) :
    fullValue (hs.system t.base ht.base false) (ht.system s.base hs.base true) T C e 1 u =
    s.ordered t e u false T + s.ordered t e u true C := by
  rw [fullValue,edgeValue,vacuum_zero hu hv ha hb hm hc]
  have hn : (0:ℝ) * emptyRead (s.parts false) (t.parts true) u = 0 := by ring
  rw [hn,sub_zero,collect_eq,collect_eq]
  rw [← branches hs ht hu ha hb,← branches hs ht hu ha hb]
  simp only [weigh_add]
  abel

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
