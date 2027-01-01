import PackFormCheck
import KinkMatrixInterpolate

/-! Cubic certificates with arbitrary intermediate dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.PackForm
open KinkMatrix Matrix Finset Join KitaevLimit Theory.KitaevCut.Localization
noncomputable section

variable {n i j m k : ℕ} {a b : ℤ}

open Kink ReflectCut
variable {d : ℕ} {s t : ℝ}
abbrev denom : ℤ := 1000000000
abbrev factor : ℤ := denom * unit * unit

structure Point (n k d : ℕ) where
  src : ZM d n
  dst : ZM d n
  test : ZM k n
  form : ZM d d
  mult : ZM k k

def term (b : ℤ) (T : ZM n n) (A B C : Point n k d) : ZM n n :=
  KinkMatrix.sub (KinkMatrix.sub (plus (scale factor T)
    (scale b (sandwich A.src C.form B.src)))
    (scale 8 (sandwich A.dst C.form B.dst)))
    (scale 8 (sandwich A.test C.mult B.test))

def middle (b : ℤ) (T : ZM n n) (A B : Point n k d) :=
  plus (plus (term b T A A B) (term b T A B A)) (term b T B A A)

def Good (b : ℤ) (T : ZM n n) (A B : Point n k d) : Prop :=
  nn A.mult = true ∧ nn B.mult = true ∧
  ∀ x : V n, (∃ i, 0 < x i) →
    0 < bil x (term b T A A A) x ∧
    0 < bil x (middle b T A B) x ∧
    0 < bil x (middle b T B A) x ∧
    0 < bil x (term b T B B B) x

theorem accept {T : ZM n n} {A B : Point n k d} {F G H J : ZM n n}
    (ha : nn A.mult = true) (hb : nn B.mult = true)
    (h0 : strict (term b T A A A) F = true)
    (h1 : strict (middle b T A B) G = true)
    (h2 : strict (middle b T B A) H = true)
    (h3 : strict (term b T B B B) J = true) : Good b T A B :=
  ⟨ha,hb,fun x hx => ⟨strict_pos h0 x hx,strict_pos h1 x hx,
    strict_pos h2 x hx,strict_pos h3 x hx⟩⟩

def fastTerm (b : ℤ) (T : ZM n n) (A B C : Point n k d) : Fast (term b T A B C) :=
  diff (diff (add (times factor (readMat T))
    (times b (pull A.src C.form B.src)))
    (times 8 (pull A.dst C.form B.dst)))
    (times 8 (pull A.test C.mult B.test))

def fastMiddle (b : ℤ) (T : ZM n n) (A B : Point n k d) : Fast (middle b T A B) :=
  add (add (fastTerm b T A A B) (fastTerm b T A B A)) (fastTerm b T B A A)

end
end Theory.KitaevCut.PackForm
