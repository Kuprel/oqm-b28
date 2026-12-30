import InsetMistTest

/-!
# Rounding after a left action, a right action or a pairing
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Guard (Rows)
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N}
    {A B C : Rows} {a b x y : ℝ}

theorem Near.liftRows {X : Matrix I J ℝ} {W : N → Matrix J K ℝ}
    (hx : Near p q (slab q.n A) Iron.scale X a)
    (hw : Near (q.times r) s (slab s.n B) Iron.scale (bundle W) b)
    (hn : q.n ≤ 512) (hr : 0 < r.n)
    (hs : Box ((slab q.n A).mat p q Iron.scale) x)
    (ht : Box ((slab s.n B).mat (q.times r) s Iron.scale) y)
    (hc : ∀ i < p.n*r.n, liftRows q.n r.n s.n A B C i = true) :
    Near (p.times r) s (slab s.n C) Iron.scale (bundle fun t => X*W t)
      (error q.n a b x y + residue) := by
  simp only [Iron.liftRows,advance_eq,Bool.and_eq_true] at hc
  exact (hx.left_small hw hr hs ht).trim (clipped_fit (fun i hi => (hc i hi).1))
    (short_cap hn) fun i hi => (hc i hi).2

theorem Near.spinRows {X : Matrix K J ℝ} {W : N → Matrix I J ℝ}
    (hx : Near r q (slab q.n A) Iron.scale X a)
    (hw : Near (p.times q) s (slab s.n B) Iron.scale (bundle W) b)
    (hn : q.n ≤ 512) (hr : 0 < r.n)
    (hs : Box ((slab q.n A).mat r q Iron.scale) x)
    (ht : Box ((slab s.n B).mat (p.times q) s Iron.scale) y)
    (hc : ∀ i < p.n*r.n, spinRows q.n r.n s.n A B C i = true) :
    Near (p.times r) s (slab s.n C) Iron.scale (bundle fun t => W t*Xᵀ)
      (error q.n b a y x + residue) := by
  simp only [Iron.spinRows,spin_eq,Bool.and_eq_true] at hc
  exact (hx.right_small hw hr hs ht).trim (clipped_fit (fun i hi => (hc i hi).1))
    (short_cap hn) fun i hi => (hc i hi).2

theorem Near.round_pair {X Y : N → Matrix I J ℝ}
    (h : Near (p.times q) s (slab s.n A) Iron.scale (bundle X) a)
    (g : Near (p.times q) s (slab s.n B) Iron.scale (bundle Y) b)
    (hn : p.n*q.n ≤ 32768)
    (hc : ∀ i < s.n, roundTrans (p.n*q.n) s.n s.n A B C i = true) :
    Near s s (slab s.n C) Iron.scale (paired X Y)
      (error (p.n*q.n) a b (2^24) (2^24) + residue) := by
  simp only [roundTrans,loss_eq,Bool.and_eq_true] at hc
  have ht : 4*(p.n*q.n*radius*radius+Iron.scale*radius) ≤ radix :=
    le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)) _)) (by decide)
  exact (h.t_times_small g h.raw_box g.raw_box).trim (clipped_fit (fun i hi => (hc i hi).1))
    ht fun i hi => (hc i hi).2

end
end Theory.KitaevCut.Inset.Machine.Iron
