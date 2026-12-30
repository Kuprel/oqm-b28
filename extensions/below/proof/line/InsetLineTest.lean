import InsetLineTriple

/-!
# A boundary test of fixed size

Four independent matrix inequalities leave a last inequality on a
common triple and its two lifts. There is no parameter for the number
of sites in these tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Bridge
noncomputable section

structure Table (I J K L H G : Type) where
  s : SideData I K H
  t : SideData J L G
  C : Joint I J
  Z : Matrix I I ℝ
  A : Matrix H H ℝ
  B : Matrix G G ℝ
  W : Matrix I I ℝ
  V : Matrix J J ℝ
  β : ℝ
  γ : ℝ

namespace Table
variable {I J K L H G : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype H] [Fintype G] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [DecidableEq H] [DecidableEq G]
variable (p : Table I J K L H G)

def T := tensors p.s.Y p.t.Y

def first := p.s.primary p.Z p.β p.γ

def last := p.t.secondary p.β

def seam (c : Triple I J) (X : Triple H J) (R : Triple G I) :=
  p.s.marginAt p.t p.C c.x X.x R.x X.z - 4 * box p.s.vac p.t.Y c.x

def wall (c : Triple I J) (X : Triple H J) (R : Triple G I) :=
  X.term p.A p.first p.V p.t.Y +
  p.β * R.term p.B p.last p.W (p.s.Y + p.Z) + p.seam c X R

structure Ready (e : ℝ) : Prop where
  left : p.s.Good true e
  right : p.t.Good false e
  low : p.s.base.Valid
  back : p.t.base.Valid
  high : p.s.full.Valid
  rear : p.t.full.Valid
  sym : p.s.Yᵀ = p.s.Y
  sym' : p.t.Yᵀ = p.t.Y
  off : OffBlock p.s.base.tag p.s.Y
  even : DiagonalBlock p.t.base.tag p.t.Y
  separated : DiagonalBlock p.s.base.tag p.Z
  odd : OffBlock p.t.full.tag (p.t.main false)
  main : switch p.s.base.tag p.t.base.tag p.T
  corr : switch p.s.base.tag p.t.base.tag p.C
  beta : 0 < p.β
  gamma : 0 ≤ p.γ

structure Tests : Prop where
  first : (test p.s.full.ports p.first p.A).PosSemidef
  one : (test p.t.base.ports p.t.Y p.V).PosSemidef
  last : (test p.t.full.ports p.last p.B).PosSemidef
  two : (test p.s.base.ports (p.s.Y + p.Z) p.W).PosSemidef
  join : ∀ (c : Triple I J) (X : Triple H J) (R : Triple G I), c.Fit p.s.base p.t.base → p.s.Lift p.t.base c X →
    p.t.Lift p.s.base c.turn R → 0 ≤ p.wall c X R

variable {p} {e : ℝ} {n : ℕ} {u : Series}

theorem Ready.edge (hp : p.Ready e) (w : p.Tests) (hu : Stops n u) (hv : Pure 1 u)
    (hz : u [] = 0) :
    0 ≤ nodes n (value (cut p.s.full p.t.base u) p.first p.t.Y) +
      p.β * nodes n (value (cut p.t.full p.s.base (reflected u)) p.last (p.s.Y+p.Z)) +
      p.seam (pick p.s.base p.t.base u) (pick p.s.full p.t.base u)
        (pick p.t.full p.s.base (reflected u)) := by
  have hr := hp.right.lift_pick hu.mirror (mirror_pure hv) hz hp.rear hp.low
  rw [← turn_pick hu] at hr
  have h := w.join _ _ _ (fit_pick hu hv hz hp.low hp.back)
    (hp.left.lift_pick hu hv hz hp.high hp.back) hr
  exact le_trans h (add_le_add (add_le_add
    (pick_splice hu hp.high hp.back w.first w.one)
    (mul_le_mul_of_nonneg_left (pick_splice hu.mirror hp.rear hp.low w.last w.two)
      hp.beta.le)) le_rfl)

end Table
end
end Theory.KitaevCut.Inset.Ends.Line
