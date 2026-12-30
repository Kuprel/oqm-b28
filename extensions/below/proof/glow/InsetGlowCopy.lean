import InsetGlowTest

/-!
# Repacking signed arrays and exchanging two tensor indices
-/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Board Ends Ends.Line Matrix
open Guard (Rows)
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {q : Frame J} {s : Frame N} {A B : Board} {k u : ℕ} {x : ℝ}

theorem Board.same_cells (ha : Fits p.n q.n A) (hb : Fits p.n q.n B)
    (hc : A.cap + B.cap < radix) (h : ∀ i < p.n, B.row i = A.row i) (i : I) (j : J) :
    A.cell (p.val i) (q.val j) = B.cell (p.val i) (q.val j) := by
  have hr := (ha.packed _ (p.bound i)).symm.trans ((h _ (p.bound i)).symm.trans
    (hb.packed _ (p.bound i)))
  apply pack_unique hr _ _ (q.bound j)
  intro t ht
  exact (abs_sub _ _).trans_lt ((add_le_add (ha.limit _ (p.bound i) t ht)
    (hb.limit _ (p.bound i) t ht)).trans_lt (by exact_mod_cast hc))

theorem Near.same {X : Matrix I J ℝ} (ha : Near p q A u X x)
    (hb : Fits p.n q.n B) (hc : A.cap+B.cap < radix) (h : ∀ i < p.n, B.row i = A.row i) :
    Near p q B u X x := by
  have he : A.mat p q u = B.mat p q u := by
    ext i j
    simp only [mat,of_apply,Board.same_cells (p := p) (q := q) ha.fits hb hc h i j]
  exact ⟨hb,ha.scale,by rw [← he]; exact ha.close⟩

theorem Near.copy {X : Matrix I J ℝ} (ha : Near p q A Iron.scale X x)
    {Z : Rows} (hc : A.cap+radius < radix) (h : ∀ i < p.n, copyRow q.n k A Z i = true) :
    Near p q (slab q.n Z) Iron.scale X x := by
  simp only [copyRow,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ha.same (clipped_fit (fun i hi => (h i hi).1)) hc (fun i hi => (h i hi).2)

theorem Near.exchange {X : N → Matrix I J ℝ} {Z : Rows}
    (ha : Near (p.times q) s (slab s.n Z) u (bundle X) x) :
    Near (q.times p) s (slab s.n (swapRows q.n p.n Z)) u (bundle fun t => (X t)ᵀ) x := by
  have hk (i : ℕ) (hi : i < q.n*p.n) : i%p.n*q.n+i/p.n < p.n*q.n := by
    have hn := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    apply comp_index (Nat.mod_lt _ hn)
    exact (Nat.div_lt_iff_lt_mul hn).2 hi
  refine ⟨ha.fits.selected (p := fun i => i%p.n*q.n+i/p.n) hk,ha.scale,?_⟩
  rintro ⟨j,i⟩ t
  have hh := ha.close (i,j) t
  simpa only [Matrix.sub_apply,Board.mat,Frame.times,of_apply,slab,raw,swapRows,
    Nat.mul_add_mod_of_lt (p.bound i),Frame.quotient (p.bound i),bundle,transpose_apply] using hh

end
end Theory.KitaevCut.Inset.Machine.Iron
