import InsetArrayRound

/-!
# Recovering the shortened opposite storage form

The same computation covers both orientations. For the second lift
the rational multiplier on the low storage matrix is smaller than one.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Block
open Ends Ends.Line Matrix Minor
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {r : Frame J} {s : Frame N} {b : Block} {u : Storage} {m n k : ℕ}

def raised (b : Block) (n : ℕ) := (slab n b.Q).add (diag (2^164))

def rescale (b : Block) (u : Storage) (n k : ℕ) :=
  snap (width n) (2^30) 100000 ((u.result n).scale k) (b.raised (width n))

theorem Checked.raised_fit (g : b.Checked m (width n) k) :
    Board.Fits (width n) (width n) (b.raised (width n)) :=
  g.fq.plus (diag_fit _ _)

theorem Checked.short [DecidableEq J] {a : Basis J} {Q : Matrix J J ℝ}
    {j : ℕ} (g : b.Checked m (width r.n) n) (hu : u.Checked r.n)
    (hr : r.n ≤ 40) (hj : j ≤ 100000) (ha : u.Represents r a Q Storage.fine)
    (hs : Qᵀ = Q) (h : ∀ i < width r.n, b.rescale u r.n j i = true) :
    Near r.extra r.extra (slab (width r.n) b.Q) scale
      (shortened (((j:ℝ)/100000) • test a.ports Q (u.held r)))ᵀ (1/2^157) := by
  have ho := (hu.approx (by omega) ha).widen (Storage.low_budget hr)
  have hc : 4*(((u.result r.n).scale j).cap + 100000*(b.raised (width r.n)).cap) ≤ radix := by
    simp only [Board.scale,Int.natAbs_natCast,Storage.result,slab,Board.raw,raised,
      Board.add,diag,Int.natAbs_pow]
    exact le_trans (Nat.mul_le_mul_left 4
      (Nat.add_le_add_right (Nat.mul_le_mul_right radius hj) _)) (by decide)
  have hh := (ho.smul j (by decide : 0 < (100000:ℕ))).snap_to g.raised_fit
    scale_pos (by decide) (by decide : 0 < 2^30) (by decide) hc h
  have ht := hh.close
  have hd := Storage.check_transpose a.ports (u.held r) hs hu.sym
  rw [raised,add_mat,diag_mat] at ht
  refine ⟨g.fq,scale_pos,?_⟩
  rw [shortened,transpose_sub,transpose_smul,transpose_smul,transpose_one,hd,sub_right_comm,
    ← sub_add_eq_sub_sub]
  have hv : (((2^164:ℤ):ℝ)/scale) = (1/2^60:ℝ) := by norm_num [scale]
  rw [hv,Int.cast_natCast,Nat.cast_ofNat] at ht
  apply ht.weaken
  have hj' : (j:ℝ) ≤ 100000 := by exact_mod_cast hj
  rw [abs_of_nonneg (by positivity)]
  norm_num [scale]
  linarith only [hj']

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Block
