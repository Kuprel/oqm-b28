import InsetJointConvolution

/-!
# Two storage functions attached to a pair of words

The second storage uses the preceding input in addition to the run
sum. The two first coefficients vanish at index zero.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

def Form.eval (h : Form) (x y : ℝ) := h.a*x^2 + 2*h.b*x*y + h.c*y^2

theorem Form.zero (h : Form) : h.eval 0 0 = 0 := by simp [eval]

theorem Form.scale (h : Form) (s x y : ℝ) :
    h.eval (s*x) (s*y) = s^2 * h.eval x y := by unfold eval; ring

structure Field where
  A : ℕ → ℕ → ℝ
  B : ℕ → ℕ → Form

def jump (K : Field) (i j : ℕ) (C s t z u v w : ℝ) : ℝ :=
  C*z^2 + (s^2*K.A (i+1) j*u^2 - K.A i j*(z+u)^2) +
    (t^2*(K.B i (j+1)).eval v z - (K.B i j).eval (z+v) w)

def output (e : ℝ) (i j : ℕ) (z u v w : ℝ) : ℝ :=
  e*(u-v) + (if i = 0 then 2*z else 0) + (if j = 0 then 0 else 2*w)

structure Storage (K : Field) (e C : ℝ) : Prop where
  first (j : ℕ) : K.A 0 j = 0
  second (i : ℕ) : K.B i 0 = ⟨0,0,0⟩
  localBound {s t : ℝ} (hs : s ∈ Radius) (ht : t ∈ Radius) (i j : ℕ) (z u v w : ℝ) :
    (output e i j z u v w)^2 / weight (i+j) ≤ jump K i j C s t z u v w

def sample (s : ℝ) (f : Series) (u : Word) := s^u.length * f u

def rest (s : ℝ) (f : Series) (u : Word) := s^u.length * leftRun f (false::u)

def previous (t : ℝ) (g : Series) (v : Word) := sample t (x ⋆ᵣ g) v

def firstValue (K : Field) (s t : ℝ) (f g : Series) (u v : Word) :=
  K.A (initial u) (initial v) * (sample s (leftRun f) u * sample t g v)^2

def lastValue (K : Field) (s t : ℝ) (f g : Series) (u v : Word) :=
  (K.B (initial u) (initial v)).eval
    (sample s f u * sample t (leftRun g) v) (sample s f u * previous t g v)

def loss (e s t : ℝ) (f g : Series) (u v : Word) :=
  cost e s t (reflected f) g (u.reverse,v)

end
end Theory.KitaevCut.Inset.Joint
