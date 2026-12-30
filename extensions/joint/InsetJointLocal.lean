import InsetJointPivots

/-!
# Real and integer versions of the local inequality

The two radius parameters of a test are the squares of the input
radii. Every stored integer has denominator 10^10.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

def P : ℤ := 10000000000
def val (x : ℤ) : ℝ := (x:ℝ)/P
def rate : ℤ := 56891083670
def lowSq : ℤ := 10236380625
def highSq : ℤ := 10256625625
def lowE : ℤ := 800000000
def highE : ℤ := 1300000000

theorem p_pos : (0:ℝ) < P := by norm_num [P]

theorem cost_ok : 0 ≤ val rate ∧ (1.0125:ℝ)^2 * val rate ≤ 2.415^2 := by
  norm_num [rate,val,P]

theorem parameter {e : ℝ} (h : e ∈ Set.Icc (0.08:ℝ) 0.13) :
    e ∈ Set.Icc (val lowE) (val highE) := by norm_num [lowE,highE,val,P] at h ⊢; exact h

theorem circle {s : ℝ} (h : s ∈ Radius) :
    s^2 ∈ Set.Icc (val lowSq) (val highSq) := by
  have hs : (1.01175:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by norm_num) h.1 2
  have ht : s^2 ≤ (1.01275:ℝ)^2 := pow_le_pow_left₀ (by linarith [h.1]) h.2 2
  constructor <;> norm_num [lowSq,highSq,val,P] at * <;> linarith

structure Node where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Node.form (n : Node) : Form := ⟨val n.b,val n.c,val n.d⟩

structure Patch where
  size : ℕ
  p : ℤ
  q : ℤ
  filler : ℤ
  first : Node
  last : Node

namespace Patch

def change (L : Patch) (s t x u v w : ℝ) :=
  val rate * x^2 + (s * val L.last.a * u^2 - val L.first.a * (x+u)^2) +
    (t * L.last.form.eval v x - L.first.form.eval (x+v) w) + (L.filler:ℝ)*w^2

def test (L : Patch) (e s t x u v w : ℝ) :=
  2000*(L.size:ℝ)*L.change s t x u v w -
    (2000+3*(L.size:ℝ)) * (e*(u-v) + L.p*x + L.q*w)^2

def base (L : Patch) (s t : ℤ) : Four :=
  let A := L.first
  let B := L.last
  ⟨rate*P - A.a*P - A.b*P + B.d*t,
    -A.a*P, B.c*t - A.b*P, -A.c*P,
    B.a*s - A.a*P, 0, 0, B.b*t - A.b*P, -A.c*P, -A.d*P + L.filler*P^2⟩

theorem base_eq (L : Patch) (s t : ℤ) (x u v w : ℝ) :
    (L.base s t).eval x u v w = (P:ℝ)^2 * L.change (val s) (val t) x u v w := by
  simp only [base,Four.eval,change,Node.form,Form.eval,val]
  push_cast
  have := p_pos
  field_simp
  ring

end Patch

end
end Theory.KitaevCut.Inset.Joint
