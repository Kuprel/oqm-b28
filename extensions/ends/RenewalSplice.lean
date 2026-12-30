import RenewalMiddle

/-!
# Double storage on a binary word

At each middle word, the pair of one-step tests gives a nonnegative
mixed difference. Summing leaves the two unsplit contributions, the
overlap and exactly two contributions with a one-bit middle.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section

variable {I J L R : Type}

/-- Simultaneous evaluation at each end of a middle word. -/
structure Link [Fintype L] [Fintype R] (a : Ports I L) (b : Ports J R)
    (X : Word → Matrix I J ℝ) (w : Word) (Y : Matrix L R ℝ) : Prop where
  center : a.root * Y * b.rootᵀ = X w
  before (i : Bool) : a.child i * Y * b.rootᵀ = X (i :: w)
  after (j : Bool) : a.root * Y * (b.child j)ᵀ = X (w ++ [j])
  both (i j : Bool) : a.child i * Y * (b.child j)ᵀ = X (i :: w ++ [j])

variable [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable {a : Ports I L} {b : Ports J R} {X : Word → Matrix I J ℝ}
variable {K D : Matrix I I ℝ} {H F : Matrix J J ℝ} {n : ℕ}

def value (X : Word → Matrix I J ℝ) (P : Matrix I I ℝ) (Q : Matrix J J ℝ) :
    Series := fun w => box P Q (X w)

def shortState (n : ℕ) (X : Word → Matrix I J ℝ) : Prop :=
  ∀ w, n ≤ w.length → X w = 0

omit [Fintype L] [Fintype R] in
theorem shortState.stops (hx : shortState n X) (P : Matrix I I ℝ) (Q : Matrix J J ℝ) :
    Stops n (value X P Q) := by
  intro w hw
  rw [value,hx w hw,box_zero]

set_option maxHeartbeats 800000 in
theorem mixed (ha : (test a K D).PosSemidef) (hb : (test b H F).PosSemidef)
    {w : Word} {Y : Matrix L R ℝ} (h : Link a b X w Y) :
    0 ≤ value X K H w - front (value X D H) w -
      back (value X K F) w + front (back (value X D F)) w := by
  have h0 := box_nn ha hb Y
  simp only [test,box_add_left,box_add_right,box_pull,
    h.center,h.before,h.after,h.both,box_sub_left,box_sub_right] at h0
  simp only [front,back,value,List.cons_append] at h0 ⊢
  linarith only [h0]

def remainder (D K : Matrix I I ℝ) (F H : Matrix J J ℝ)
    (x y z : Matrix I J ℝ) :=
  box K F x + box D (H-F) x + box D F y + box D F z

theorem splice (ha : (test a K D).PosSemidef) (hb : (test b H F).PosSemidef)
    (hx : shortState n X) (hl : ∀ w, ∃ Y, Link a b X w Y) :
    remainder D K F H (X []) (X [false]) (X [true]) ≤ nodes n (value X K H) := by
  have hh := telescope (a := value X K H) (hx.stops D H)
    (hx.stops K F) (hx.stops D F) (fun w => mixed ha hb (hl w).choose_spec)
  simp only [remainder,box_sub_right,value] at hh ⊢
  linarith only [hh]

end
end Theory.KitaevCut.Renewal.Ends
