import InsetPadPorts

/-!
# Row signs and transposition
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Ends Ends.Line Board Minor
namespace Board

def paint (f : ℕ → Bool) (A : Board) : Board where
  cell i j := if f i then -A.cell i j else A.cell i j
  row i := if f i then -A.row i else A.row i
  cap := A.cap

def turn (m : ℕ) (A : Board) : Board where
  cell i j := A.cell j i
  row i := Guard.total (fun t => A.cell t i * (radix:ℤ)^t) m
  cap := A.cap

variable {m n : ℕ} {A : Board}

theorem Fits.paint (h : Fits m n A) (f : ℕ → Bool) : Fits m n (A.paint f) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · cases he : f i
    · simpa only [Board.paint,he,Bool.false_eq_true,↓reduceIte] using h.packed i hi
    · have ht := (h.scale_by (-1)).packed i hi
      simpa only [Board.paint,he,↓reduceIte,Board.scale,neg_one_mul] using ht
  · cases he : f i <;> simpa [Board.paint,he] using h.limit i hi j hj

theorem Fits.turn (h : Fits m n A) : Fits n m (A.turn m) := by
  refine ⟨fun i hi => Guard.total_eq _ _,fun i hi j hj => h.limit j hj i hi⟩

end Board

noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {p : Frame I} {q : Frame J}
    {X : Matrix I J ℝ} {u : ℕ} {A : Board} {a : ℝ}

theorem Near.turn (h : Near p q A u X a) : Near q p (A.turn p.n) u Xᵀ a :=
  ⟨h.fits.turn,h.scale,fun j i => h.close i j⟩

theorem Near.paint (h : Near p q A u X a) (b : Basis I) (f : ℕ → Bool)
    (he : ∀ i, b.tag i = Coef.polarity (f (p.val i))) :
    Near p q (A.paint f) u (Ends.Line.marked b X) a := by
  refine ⟨h.fits.paint f,h.scale,?_⟩
  intro i j
  cases hd : f (p.val i)
  · simpa [Matrix.sub_apply,he,Ends.Line.marked,Coef.polarity,hd,Board.mat,Board.paint] using h.close i j
  · have ht := (abs_neg ((X-A.mat p q u) i j)).le.trans (h.close i j)
    simpa [Matrix.sub_apply,he,Ends.Line.marked,Coef.polarity,hd,Board.mat,Board.paint,neg_div,
      sub_eq_add_neg,add_comm] using ht

theorem Near.shade {n : ℕ} {s : Shell.Side} {Y : Matrix (Fin n) J ℝ}
    (h : Near (Frame.ord n) q A u Y a) :
    Near (Frame.ord n) q (A.paint s.odd) u (Ends.Line.marked (s.basis n) Y) a :=
  h.paint (s.basis n) s.odd (fun _ => rfl)

theorem Near.mult (h : Near p q A u X a) (c : ℤ) :
    Near p q (A.scale c) u ((c:ℝ) • X) (|(c:ℝ)| * a) := by
  simpa only [Nat.mul_one,Nat.cast_one,div_one] using h.smul c (by decide : 0 < 1)

theorem Near.negative (h : Near p q A u X a) :
    Near p q (A.scale (-1)) u (-X) a := by
  simpa using h.mult (-1)

end
end Theory.KitaevCut.Inset.Machine.Iron
