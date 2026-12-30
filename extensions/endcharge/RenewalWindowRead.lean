import RenewalShiftedEnd

/-!
# Reading specified output words from the center and the one-bit sections

A middle of two or more letters is shortened to a single bit. Move
the first bit into the left column and any remaining bits into the
right one. For the five test words at most one bit moves to either end.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

abbrev Reader := Series → Series → ℝ
abbrev LocalRead := Option Bool → Reader

def atWord (u : Series) (w : Word) : Reader := fun p q => middleOf p q u w

def nearby (u : Series) : LocalRead
  | none => atWord u []
  | some c => atWord u [c]

def locate (F : LocalRead) (p q : Series) : Series
  | [] => F none p q
  | [c] => F (some c) p q
  | i :: j :: w => F (some j) (p ⋆ᵣ letter [i]) (letter w ⋆ᵣ q)

variable {n : ℕ} {u : Series}

theorem locate_middle (hu : Stops n u) (p q : Series) :
    locate (nearby u) p q = middleOf p q u := by
  funext w
  rcases w with _|⟨i,_|⟨j,w⟩⟩
  · rfl
  · rfl
  · change middleOf _ _ u [j] = _
    rw [middle_read hu,middle_read hu,assoc,letter_cons i (j :: w),letter_cons j w,assoc,assoc]

variable {I J : Type} [Fintype I] [Fintype J] {r : ℝ}

def selected (a : Basis I) (b : Basis J) (F : LocalRead) (k : PairIndex I J) :=
  a.col true k.2.1.1 ⋆ᵣ
    clip k.1 (locate F (a.col true k.2.2.1) (b.col false k.2.2.2)) ⋆ᵣ b.col false k.2.1.2

def nearOutput (a : Basis I) (b : Basis J) (T C : Joint I J) (F : LocalRead) (w : Word) :=
  if cutGate w then collectPairs T C (fun k => selected a b F k w) else 0

theorem selected_word (hu : Stops n u) (a : Basis I) (b : Basis J) (k : PairIndex I J) :
    selected a b (nearby u) k = tile a b k u := by
  rw [selected,locate_middle hu,tile,inserted]

theorem near_output (hu : Stops n u) (h0 : u [] = 0) (hr : r ≠ 0) (a : Basis I)
    (b : Basis J) (T C : Joint I J) (w : Word) :
    coord r ((multiplier r (a.col true) (b.col false) T C).act u) w =
    nearOutput a b T C (nearby (coord r u)) w := by
  rw [mult_output hu h0 hr,mask,tiles_at,nearOutput]
  simp only [selected_word (weighted_stop hu r)]

def nearSquares (a : Basis I) (b : Basis J) (T C : Joint I J)
    (S : Finset Word) (F : LocalRead) := ∑ w ∈ S, nearOutput a b T C F w ^ 2

theorem near_squares (hu : Stops n u) (h0 : u [] = 0) (hr : r ≠ 0) (a : Basis I)
    (b : Basis J) (T C : Joint I J) (S : Finset Word) :
    (∑ w ∈ S, Lengths.point r ((multiplier r (a.col true) (b.col false) T C).act u) w) =
    nearSquares a b T C S (nearby (coord r u)) := by
  exact Finset.sum_congr rfl (fun w _ => congrArg (· ^ 2) (near_output hu h0 hr a b T C w))

end
end Theory.KitaevCut.Renewal.Ends
