import InsetLineSplit

/-!
# The common low moments

The left and right storage remainders have a shared triple of small
matrices. Projecting a child at a letter gives the same matrix as
projecting the root on the block of appended columns.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

structure Triple (I J : Type) where
  x : Matrix I J ℝ
  z : Bool → Matrix I J ℝ

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series} {e : ℝ} {a : Basis I} {b : Basis J}

def Triple.turn (c : Triple I J) : Triple J I := ⟨c.xᵀ, fun d => (c.z d)ᵀ⟩

def pick (a : Basis I) (b : Basis J) (u : Series) : Triple I J :=
  ⟨cut a b u [], fun d => cut a b u [d]⟩

theorem turn_pick (hu : Stops n u) (a : Basis I) (b : Basis J) :
    (pick a b u).turn = pick b a (reflected u) := by
  simp only [Triple.turn,pick,reverse_cut hu,List.reverse_nil,List.reverse_singleton]

theorem mirror_pure (hv : Pure 1 u) : Pure 1 (reflected u) := by
  funext w
  change sign w * u w.reverse = 1 * u w.reverse
  simpa only [sign_reverse] using hv.at_word w.reverse

variable [DecidableEq I] [DecidableEq J] [DecidableEq H]

def Triple.Fit (a : Basis I) (b : Basis J) (c : Triple I J) :=
  Visible (a.side true) (b.side false) 1 c.x (c.z false) (c.z true)

theorem fit_pick (hu : Stops n u) (hv : Pure 1 u) (hz : u [] = 0) (ha : a.Valid) (hb : b.Valid) :
    (pick a b u).Fit a b := by
  rw [Triple.Fit,pick]
  simp only [cut_states hu]
  exact visible (Basis.sound ha true) (Basis.sound hb false) hv hu hz

def Triple.term (c : Triple I J) (D A : Matrix I I ℝ) (V U : Matrix J J ℝ) :=
  remainder D A V U c.x (c.z false) (c.z true)

theorem pick_splice (hu : Stops n u) (ha : a.Valid) (hb : b.Valid)
    {D A : Matrix I I ℝ} {V U : Matrix J J ℝ}
    (ht : (test a.ports A D).PosSemidef) (hs : (test b.ports U V).PosSemidef) :
    (pick a b u).term D A V U ≤ nodes n (value (cut a b u) A U) := by
  rw [Triple.term,pick]
  simp only [cut_states hu]
  exact splice ht hs (states_short _ _ _ _)
    (states_link (Basis.sound ha true) (Basis.sound hb false) _ _)

namespace SideData

structure Lift (s : SideData I K H) (b : Basis J) (c : Triple I J) (X : Triple H J) : Prop where
  fit : X.Fit s.full b
  root : s.route.low * X.x = c.x
  child (d : Bool) : s.route.low * X.z d = c.z d
  insert (d : Bool) : s.route.ap d * X.x = c.z d

variable [DecidableEq K] {s : SideData I K H} {left : Bool}

theorem Good.lift_pick (h : s.Good left e) (hu : Stops n u) (hv : Pure 1 u) (hz : u [] = 0)
    (hs : s.full.Valid) (hb : b.Valid) :
    s.Lift b (pick s.base b u) (pick s.full b u) :=
  ⟨fit_pick hu hv hz hs hb,(h.base_at b hu []).symm,
    fun d => (h.base_at b hu [d]).symm,fun d => (h.inserted b hu [] d).symm⟩

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
