import InsetIronBlocks

/-!
# Checking the loss of precision after a product

Two scale factors occur in a product. A supplied single-scale result
is accepted if all scaled residual coefficients are small. This
statement concerns arbitrary real matrices represented by the input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Minor KitaevCheck
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
    {p : Frame I} {q : Frame J} {A B : Board} {n m : ℕ} {X : Matrix I J ℝ} {a : ℝ}

theorem fit_slab {V : Guard.Rows} (h : ∀ i < m, Board.checkRaw n radius V i = true) :
    Board.Fits m n (slab n V) := Board.Fits.raw_of h (by decide)

theorem scale_pos : 0 < scale := by decide

theorem add_mat (A B : Board) (p : Frame I) (q : Frame J) (u : ℕ) :
    (A.add B).mat p q u = A.mat p q u + B.mat p q u := by
  ext; simp only [Board.mat,Board.add,of_apply,Matrix.add_apply,Int.cast_add,add_div]

theorem sub_mat (A B : Board) (p : Frame I) (q : Frame J) (u : ℕ) :
    (A.sub B).mat p q u = A.mat p q u - B.mat p q u := by
  ext; simp only [Board.mat,Board.sub,of_apply,Matrix.sub_apply,Int.cast_sub,sub_div]

theorem recover (A : Board) (p : Frame I) (q : Frame J) :
    (A.scale scale).mat p q (scale*scale) = A.mat p q scale := by
  ext i j
  have h : (scale:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast scale_pos)
  simp only [Board.mat,Board.scale,of_apply,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    mul_div_mul_left _ _ h]

def residue : ℝ := 1/2^194
def guardRate : ℝ := 1/2^49

theorem agree_bound (ha : Board.Fits p.n q.n A) (hb : Board.Fits p.n q.n B)
    (hc : 4*(A.cap+scale*B.cap) ≤ radix)
    (h : ∀ i < p.n, agree q.n A B i = true) :
    Box (A.mat p q (scale*scale) - B.mat p q scale) residue := by
  have ht := (ha.minus (hb.scale_by scale)).checked (r := wiggle) (by decide) (by decide)
    (by simpa only [Board.sub,Board.scale,Int.natAbs_natCast] using hc) h
  have hh := bounded p q _ (scale*scale) ht
  rw [sub_mat,recover] at hh
  exact hh.weaken (by norm_num [scale,wiggle,residue])

theorem Near.trim (ha : Near p q A (Iron.scale*Iron.scale) X a) (hb : Board.Fits p.n q.n B)
    (hc : 4*(A.cap+Iron.scale*B.cap) ≤ radix)
    (h : ∀ i < p.n, agree q.n A B i = true) :
    Near p q B Iron.scale X (a+residue) := by
  refine ⟨hb,scale_pos,?_⟩
  simpa only [sub_add_sub_cancel] using ha.close.plus (agree_bound ha.fits hb hc h)

theorem symmetric (p : Frame I) (A : Board) (u : ℕ)
    (h : ∀ i < p.n, symmetricRow p.n A i = true) :
    (A.mat p p u)ᵀ = A.mat p p u := by
  have ht (i j : I) (hij : p.val j ≤ p.val i) :
      A.cell (p.val i) (p.val j) = A.cell (p.val j) (p.val i) :=
    of_decide_eq_true (every_eq.mp (h _ (p.bound i)) _ (by omega : p.val j < p.val i+1))
  ext i j
  simp only [Board.mat,of_apply,transpose_apply]
  rcases le_total (p.val j) (p.val i) with he|he
  · rw [ht i j he]
  · rw [ht j i he]

end
end Theory.KitaevCut.Inset.Machine.Iron
