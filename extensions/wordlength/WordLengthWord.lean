import WordLengthLetter

/-! Move the sign or flip through a complete word, charging only the letters crossed. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

def output (l : List Bool) (v : V n) := applyWord (idle n) (move n) v l
def charge (l : List Bool) := (l.map price).sum

theorem output_last (l : List Bool) (b : Bool) (x : V n) :
    output (l ++ [b]) x = letter n b *ᵥ output l x := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih => exact ih (letter n c *ᵥ x)

theorem built (l : List Bool) (h : Both u) : Both (output l u) := by
  induction l generalizing u with
  | nil => exact h
  | cons c l ih => exact ih (h.letter c)

theorem total_last (l : List Bool) (b : Bool) :
    charge (l ++ [b]) = charge l + price b := by simp [charge]

theorem at_most (l : List Bool) : charge l ≤ 4*l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [charge]
  | append_singleton l b ih =>
    rw [total_last,List.length_append,List.length_singleton]
    have h : price b ≤ 4 := by cases b <;> decide
    omega

theorem estimate {M : Action n} (h : Ready M) (hu : Both u) (e : M u = u)
    (hv : Both v) (hw : P0 w) (hc : Cover v w) (l : List Bool) :
    (n:ℝ) * (output l u ⬝ᵥ w - M (output l u) ⬝ᵥ w) ≤
      charge l * (output l u ⬝ᵥ v) := by
  induction l using List.reverseRecOn generalizing v w with
  | nil =>
    change (n:ℝ) * (u ⬝ᵥ w - M u ⬝ᵥ w) ≤ (charge [] : ℝ)*(u ⬝ᵥ v)
    simp [e,charge]
  | append_singleton l b ih =>
    have ha := ih (hv.letter b) (hw.letter b) (hc.letter b)
    have hb := bound_letter h (built l hu) hv hw hc b
    rw [total_last,output_last,Nat.cast_add,letter_dot b (output l u) w,
      letter_dot b (output l u) v]
    rw [letter_dot b (output l u) v] at hb
    linarith only [ha,hb]

end
end Theory.KitaevCut.WordLength
