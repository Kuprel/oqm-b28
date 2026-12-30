import InsetLineAdjacent

/-!
# A local expression for the whole derivative

The infinite series in the two substitutions enter the boundary only
through three mixed Gram matrices for each end.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K L H G : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype H] [Fintype G] {n : ℕ} {u : Series} {e : ℝ}

theorem effect_sw (D : Joint I J) (X : Matrix I J ℝ) :
    effect (sw D) Xᵀ = (effect D X)ᵀ := by
  ext i j
  simp only [effect,sw,of_apply,transpose_apply,Prod.swap_prod_mk]
  rw [Finset.sum_comm]

theorem inner_sum (A B C : Matrix I J ℝ) :
    innerM (A+B) C = innerM A C + innerM B C := by
  simp only [innerM,Matrix.add_apply,_root_.add_mul,Finset.sum_add_distrib]

namespace SideData
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def marginAt (s : SideData I K H) (t : SideData J L G) (D : Joint I J)
    (x : Matrix I J ℝ) (X : Matrix H J ℝ) (R : Matrix G I ℝ) (Z : Bool → Matrix H J ℝ) :=
  let g := effect D x
  s.contact (mixedInverse s.aux t.base) t.Y x X +
  t.contact (mixedInverse t.aux s.base) s.Y xᵀ R +
  s.fixed (mixedInverse s.aux t.base) x g X +
  t.fixed (mixedInverse t.aux s.base) xᵀ gᵀ R +
  2 * innerM (s.Y * x * t.Yᵀ + g) (s.touch t.base Z)

variable {s : SideData I K H} {t : SideData J L G}

theorem Good.total (ls : s.Good true e) (rs : t.Good false e)
    (hs : s.Stable) (ht : t.Stable) (hu : Stops n u) (hv : Pure 1 u)
    (ha : s.base.Valid) (hb : t.base.Valid) (hy : s.Yᵀ = s.Y) (hw : t.Yᵀ = t.Y)
    (hm : switch s.base.tag t.base.tag (tensors s.Y t.Y))
    {C : Joint I J} (hc : switch s.base.tag t.base.tag C) :
    fullValue (hs.system t.base ht.base false) (ht.system s.base hs.base true)
      (tensors s.Y t.Y) C e 1 u =
    nodes n (value (cut s.full t.base u) (s.raw true) t.Y) +
    nodes n (value (cut t.full s.base (reflected u)) (t.raw false) s.Y) +
    s.marginAt t C (cut s.base t.base u []) (cut s.full t.base u [])
      (cut t.full s.base (reflected u) []) (fun d => cut s.full t.base u [d]) := by
  rw [expand hs ht hu hv ha hb hm hc,ordered,ordered,sw_tensors,
    ls.open_lane t.base hu hw,rs.open_lane s.base hu.mirror hy,
    ls.closed_lane t.base hu,rs.closed_lane s.base hu.mirror,
    ls.adj t.base hu ha,ls.adj t.base hu ha,reverse_cut hu _ _ [],List.reverse_nil,
    effect_sw,effect_tensor]
  unfold marginAt
  dsimp only
  rw [inner_sum,_root_.mul_add]
  abel

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
