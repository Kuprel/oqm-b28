import KinkMatrixDiag
import KinkMatrixRead

/-!
# Cubic interpolation of the integer certificates
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

abbrev unit : ℤ := 4000
abbrev den : ℤ := 10000000
abbrev weight : ℤ := den * unit * unit

structure Node (n k : ℕ) where
  src : ZM 4 n
  dst : ZM 4 n
  test : ZM k n
  form : ZM 4 4
  mult : ZM k k

def triple (b : ℤ) (T : ZM n n) (A B C : Node n k) : ZM n n :=
  sub (sub (plus (scale weight T)
    (scale b (sandwich A.src C.form B.src)))
    (scale 8 (sandwich A.dst C.form B.dst)))
    (scale 8 (sandwich A.test C.mult B.test))

def mixed (b : ℤ) (T : ZM n n) (A B : Node n k) :=
  plus (plus (triple b T A A B) (triple b T A B A)) (triple b T B A A)

def Valid (b : ℤ) (T : ZM n n) (A B : Node n k) : Prop :=
  nn A.mult = true ∧ nn B.mult = true ∧
  ∀ x : V n, (∃ i, 0 < x i) →
    0 < bil x (triple b T A A A) x ∧
    0 < bil x (mixed b T A B) x ∧
    0 < bil x (mixed b T B A) x ∧
    0 < bil x (triple b T B B B) x

theorem approve {T : ZM n n} {A B : Node n k} {F G H J : ZM n n}
    (ha : nn A.mult = true) (hb : nn B.mult = true)
    (h0 : strict (triple b T A A A) F = true)
    (h1 : strict (mixed b T A B) G = true)
    (h2 : strict (mixed b T B A) H = true)
    (h3 : strict (triple b T B B B) J = true) : Valid b T A B :=
  ⟨ha,hb,fun x hx => ⟨strict_pos h0 x hx,strict_pos h1 x hx,
    strict_pos h2 x hx,strict_pos h3 x hx⟩⟩

end
end Theory.KitaevCut.KinkMatrix
