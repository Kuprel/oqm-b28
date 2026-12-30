import InsetSpurTest

/-!
# Padding and signing an array without opening its columns
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Ends.Line.Rim
open Guard (Rows)
noncomputable section

variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N}
    {A : Board} {R : Matrix I J ℝ} {a : ℝ} {u k : ℕ}

theorem Near.put_lift {X : N → Matrix I K ℝ}
    (h : Near (p.times r) s A u (bundle X) a) (l : Loc p q k R) (ha : 0 ≤ a) :
    Near (q.times r) s (insertRows k p.n r.n A) u (bundle fun t => Rᵀ * X t) a := by
  refine ⟨h.fits.rows_pad _ _,h.scale,?_⟩
  rintro ⟨j,w⟩ t
  have hw := r.bound w
  change |(Rᵀ * X t) j w -
    (((insertRows k p.n r.n A).cell (q.val j*r.n+r.val w) (s.val t) : ℤ) : ℝ) / u| ≤ a
  by_cases e : k ≤ q.val j ∧ q.val j < k+p.n
  · obtain ⟨i,hi⟩ := p.covers (q.val j - k) (by omega)
    have hh : q.val j = k+p.val i := by omega
    have hi' := comp_index (p.bound i) hw
    rw [l.at_hit (X t) i j hh,hh,Nat.add_mul,Nat.add_assoc]
    have he : k*r.n ≤ k*r.n+(p.val i*r.n+r.val w) ∧
        k*r.n+(p.val i*r.n+r.val w) < k*r.n+p.n*r.n := by omega
    simp only [insertRows,rowsPad,ite_eq_left he,Nat.add_sub_cancel_left]
    exact h.close (i,w) t
  · have he : ¬(k*r.n ≤ q.val j*r.n+r.val w ∧ q.val j*r.n+r.val w < k*r.n+p.n*r.n) := by
      intro hf
      apply e
      constructor
      · by_contra! ht
        exact (Nat.not_lt_of_le hf.1) (comp_index ht hw)
      · by_contra! ht
        have g := Nat.mul_le_mul_right r.n ht
        rw [Nat.add_mul] at g
        omega
    rw [l.at_miss (X t) j e]
    simpa only [insertRows,rowsPad,ite_eq_right he,Int.cast_zero,zero_div,sub_zero,abs_zero] using ha

theorem Near.tint {X : N → Matrix I J ℝ} (h : Near (p.times q) s A u (bundle X) a)
    (b : Basis I) (f : ℕ → Bool) (he : ∀ i, b.tag i = Coef.polarity (f (p.val i))) :
    Near (p.times q) s (A.paint fun i => f (i/q.n)) u
      (bundle fun t => Ends.Line.marked b (X t)) a := by
  refine ⟨h.fits.paint _,h.scale,?_⟩
  rintro ⟨i,j⟩ t
  cases hd : f (p.val i)
  · simpa [Matrix.sub_apply,he,Ends.Line.marked,Coef.polarity,hd,Board.mat,Board.paint,bundle,
      Frame.times,Frame.quotient (q.bound j)] using h.close (i,j) t
  · have ht := (abs_neg ((bundle X-A.mat (p.times q) s u) (i,j) t)).le.trans (h.close (i,j) t)
    simpa [Matrix.sub_apply,he,Ends.Line.marked,Coef.polarity,hd,Board.mat,Board.paint,neg_div,
      sub_eq_add_neg,add_comm,bundle,Frame.times,Frame.quotient (q.bound j)] using ht

omit [Fintype J] in
theorem signed_times (b : Basis I) (Y : Matrix I I ℝ) (X : Matrix I J ℝ) :
    Ends.Line.marked b (Y * X) = signed b Y * X := by
  ext i j
  simp only [Ends.Line.marked,signed,Matrix.mul_apply,of_apply,Finset.mul_sum,_root_.mul_assoc]

omit [Fintype I] [Fintype J] [Fintype N] in
theorem bundle_scale (z : ℝ) (X : N → Matrix I J ℝ) :
    z • bundle X = bundle fun t => z • X t := by ext; rfl

end
end Theory.KitaevCut.Inset.Machine.Iron
