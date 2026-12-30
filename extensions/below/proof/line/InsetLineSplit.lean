import InsetLineTelescope
import InsetBridgeSplit

/-!
# Two products with small second factors

After reversal, the auxiliary term in the first product cancels its
counterpart in the second. The two other unwanted terms vanish by parity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Bridge
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series} {e : ℝ} {a : Basis I} {b : Basis J}

theorem cut_sector (hu : Stops n u) (hv : Pure 1 u) (ha : a.Valid) (hb : b.Valid)
    (w : Word) : Sector a.tag b.tag (1 * sign w) (cut a b u w) := by
  classical
  rw [cut_states hu]
  exact sector (ha.pure true) (hb.pure false) hv n w

theorem cut_cancel (hu : Stops n u) (hv : Pure 1 u) (ha : a.Valid) (hb : b.Valid)
    {Z : Matrix I I ℝ} {U : Matrix J J ℝ}
    (hz : DiagonalBlock a.tag Z) (ho : OffBlock b.tag U) (w : Word) :
    box Z U (cut a b u w) = 0 := by
  have hn : 1 * sign w ≠ 0 := by
    rw [one_mul]
    intro he
    have hh := sign_square w
    simp [he] at hh
  exact cancel (cut_sector hu hv ha hb w) hn hz ho

theorem swap_cancel (hu : Stops n u) (hv : Pure 1 u) (ha : a.Valid) (hb : b.Valid)
    {Y : Matrix I I ℝ} {U : Matrix J J ℝ}
    (hy : OffBlock a.tag Y) (hw : DiagonalBlock b.tag U) (w : Word) :
    box Y U (cut a b u w) = 0 := by
  rw [← box_swap]
  have hm : Sector b.tag a.tag (1 * sign w) (cut a b u w)ᵀ := by
    intro i j hij
    rw [_root_.mul_comm]
    exact cut_sector hu hv ha hb w j i hij
  refine cancel hm ?_ hw hy
  rw [one_mul]
  intro he
  have hh := sign_square w
  simp [he] at hh

namespace SideData

def primary (s : SideData I K H) (Z : Matrix I I ℝ) (β γ : ℝ) :=
  s.raised - β • pull s.route.low Z - γ • pull s.route.low s.vac

def secondary (s : SideData I K H) (β : ℝ) :=
  pull s.route.low s.Y + β⁻¹ • s.main false

variable {s : SideData I K H} [DecidableEq I] [DecidableEq K]

theorem Good.primary_eq (h : s.Good true e) (hu : Stops n u)
    (U : Matrix J J ℝ) (Z : Matrix I I ℝ) (β γ : ℝ) :
    nodes n (value (cut s.full b u) (s.primary Z β γ) U) =
    nodes n (value (cut s.full b u) s.raised U) - β * nodes n (value (cut s.base b u) Z U) -
      γ * nodes n (value (cut s.base b u) s.vac U) := by
  rw [← nodes_smul,← nodes_smul,← nodes_sub,← nodes_sub]
  apply congrArg (nodes n)
  funext w
  simp only [primary,value,box_sub_left,box_scalar_left,box_map,← h.base_at b hu,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem Good.secondary_eq (h : s.Good false e) (hu : Stops n u) (hv : Pure 1 u)
    (ht : s.base.Valid) (hf : s.full.Valid) (hb : b.Valid)
    {Z Y : Matrix J J ℝ} (hz : DiagonalBlock b.tag Z) (hy : OffBlock b.tag Y) (hs : Yᵀ = Y)
    (hty : DiagonalBlock s.base.tag s.Y) (hq : OffBlock s.full.tag (s.main false))
    {β : ℝ} (hβ : β ≠ 0) :
    β * nodes n (value (cut s.full b (reflected u)) (s.secondary β) (Y+Z)) =
    nodes n (value (cut s.full b (reflected u)) (s.raw false) Y) +
      β * nodes n (value (cut b s.base u) Z s.Y) := by
  rw [← reflected_nodes n (value (cut b s.base u) Z s.Y),
    ← nodes_smul,← nodes_smul,← nodes_add]
  apply congrArg (nodes n)
  funext w
  simp only [value,Pi.smul_apply,smul_eq_mul,Pi.add_apply,secondary,box_add_left,
    box_scalar_left,box_add_right,box_map,← h.base_at b hu.mirror]
  have he : box (s.main false) Z (cut s.full b (reflected u) w) = 0 := by
    rw [reverse_cut hu,box_swap]
    exact cut_cancel hu hv hb hf hz hq _
  rw [he,reverse_cut hu b s.base,box_swap,box_swap,swap_cancel hu hv hb ht hy hty]
  simp only [main,box_average _ hs,reflected,value]
  field_simp
  ring

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
