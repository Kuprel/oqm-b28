import InsetJointCells

/-!
# Testing only the distinct corners of an index rectangle
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

def samples (n : ℕ) : List ℕ := if n = 0 then [0] else [0,n]

theorem segment {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) (h0 : ∀ i ∈ samples n, 0 ≤ f i)
    (hf : ∀ i, f i = f 0 + i * (f 1 - f 0)) : 0 ≤ f k := by
  have ha := h0 0 (by unfold samples; split <;> simp)
  by_cases h : n = 0
  · rwa [show k = 0 by omega]
  have hb := h0 n (by simp [samples,h])
  have ht : (0:ℝ) < ↑n := by exact_mod_cast Nat.pos_of_ne_zero h
  apply between ht (show (k:ℝ) ∈ Set.Icc (0:ℝ) n from
    ⟨by positivity,by exact_mod_cast hk⟩) ha hb
  rw [hf n,hf k]
  exact le_of_eq (by ring)

namespace Cell

def good (D : Cell) (i j n m : ℕ) : Bool :=
  (samples n).all fun k => (samples m).all fun l => (D.piece i j k l).good

theorem inside {D : Cell} {i j n m k l : ℕ} {e s t : ℝ}
    (h : D.good i j n m = true) (hk : k ≤ n) (hl : l ≤ m)
    (he : e ∈ Set.Icc (0.08:ℝ) 0.13) (hs : s ∈ Radius) (ht : t ∈ Radius) (x u v w : ℝ) :
    0 ≤ (D.piece i j k l).test e (s^2) (t^2) x u v w := by
  simp only [good,List.all_eq_true] at h
  let F (a b : ℕ) := (D.piece i j a b).test e (s^2) (t^2) x u v w
  have H (a b : ℕ) : F a b = F 0 0 +
      (a:ℝ) * (2000 * (↑(i+j+2:ℕ):ℝ) * val D.slope.a * (s^2*u^2-(x+u)^2)) +
      (b:ℝ) * (2000 * (↑(i+j+2:ℕ):ℝ) *
        (t^2*D.slope.form.eval v x - D.slope.form.eval (x+v) w)) := D.increment ..
  apply segment hk (fun a => F a l)
  · intro a ha
    apply segment hl (F a)
    · exact fun b hb => Patch.on_box (h a ha b hb) he hs ht x u v w
    · intro b
      rw [H a b,H a 1,H a 0]
      push_cast
      ring
  · intro a
    rw [H a l,H 1 l,H 0 l]
    push_cast
    ring

end Cell

end
end Theory.KitaevCut.Inset.Joint
