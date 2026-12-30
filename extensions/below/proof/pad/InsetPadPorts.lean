import InsetPadStack

/-!
# Packing the seed and both transitions into one port matrix
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Board Ends

def Board.ports (n : ℕ) (B A C : Board) :=
  ((colsPad 0 1 B).add (colsPad 1 n A)).add (colsPad (1+n) n C)

theorem Board.Fits.ports {n : ℕ} {B A C : Board}
    (hb : Fits n 1 B) (ha : Fits n n A) (hc : Fits n n C) :
    Fits n (width n) (Board.ports n B A C) := by
  unfold width
  exact ((hb.cols_pad (by omega)).plus (ha.cols_pad (by omega))).plus (hc.cols_pad (by omega))

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p : Frame I} {a : Basis I} {d : ℝ}
    {u : ℕ} {B A C : Board}

theorem Near.ports (hb : Near p Frame.single B u a.initial d)
    (ha : Near p p A u (a.trans false) d) (hc : Near p p C u (a.trans true) d) :
    Near p p.extra (Board.ports p.n B A C) u a.ports.root d := by
  refine ⟨hb.fits.ports ha.fits hc.fits,hb.scale,?_⟩
  rintro i (x|⟨t,j⟩)
  · change |a.initial i x - ((Board.ports p.n B A C).cell (p.val i) 0:ℝ)/u| ≤ d
    simp only [Board.ports,Board.add,colsPad,Nat.zero_le,zero_add,Nat.sub_zero]
    simp
    exact hb.close i x
  · have hj := p.bound j
    cases t
    · have hy : 1 ≤ 1+p.val j ∧ 1+p.val j < 1+p.n := by omega
      have hz : ¬(1+p.n ≤ 1+p.val j ∧ 1+p.val j < 1+p.n+p.n) := by omega
      change |a.trans false i j -
        ((Board.ports p.n B A C).cell (p.val i) (1+(0*p.n+p.val j)):ℝ)/u| ≤ d
      simp only [Board.ports,Board.add,colsPad,Nat.zero_mul,Nat.zero_add]
      have hx' : ¬(0 ≤ 1+p.val j ∧ 1+p.val j < 1) := by omega
      simp only [hx',hy,hz,↓reduceIte,zero_add,add_zero,Nat.add_sub_cancel_left]
      exact ha.close i j
    · have hx : ¬(0 ≤ 1+(p.n+p.val j) ∧ 1+(p.n+p.val j) < 1) := by omega
      have hy : ¬(1 ≤ 1+(p.n+p.val j) ∧ 1+(p.n+p.val j) < 1+p.n) := by omega
      have hz : 1+p.n ≤ 1+(p.n+p.val j) ∧ 1+(p.n+p.val j) < 1+p.n+p.n := by omega
      change |a.trans true i j -
        ((Board.ports p.n B A C).cell (p.val i) (1+(1*p.n+p.val j)):ℝ)/u| ≤ d
      simp only [Board.ports,Board.add,colsPad,Nat.one_mul,Nat.zero_add]
      simp only [hx,hy,hz,↓reduceIte,zero_add,show 1+(p.n+p.val j)-(1+p.n) = p.val j by omega]
      exact hc.close i j
end
end Theory.KitaevCut.Inset.Machine.Iron
