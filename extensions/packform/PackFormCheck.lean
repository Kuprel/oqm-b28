import PackFormAction

/-! A quadratic-form check using one exact matrix-vector product per factor. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.PackForm
open KinkMatrix Matrix Finset Join KitaevLimit Theory.KitaevCut.Localization
noncomputable section

variable {n i j m k : ℕ} {a b : ℤ}

def agrees {A B : ZM n m} (X : Fast A) (Y : Fast B) :=
  decide (X.size + Y.size < base) &&
    every n (fun i => X.run (probe m) i == Y.run (probe m) i)

theorem eq {A B : ZM n m} {X : Fast A} {Y : Fast B} (h : agrees X Y = true) : A = B := by
  rw [agrees,Bool.and_eq_true] at h
  have hs : X.size + Y.size < base := of_decide_eq_true h.1
  funext i
  apply inject
  · intro j
    exact (abs_sub _ _).trans_lt ((add_le_add (X.bound i j) (Y.bound i j)).trans_lt hs)
  · have e : X.run (probe m) i = Y.run (probe m) i := eq_of_beq (each h.2 i)
    rw [X.applies,Y.applies] at e
    exact e

def pull (A : ZM k n) (Q : ZM k k) (B : ZM k n) :
    Fast (sandwich A Q B) :=
  compose (readMat (KinkMatrix.flip A)) (compose (readMat Q) (readMat B))

def square (A : ZM k n) : Fast (gram A) :=
  compose (readMat (KinkMatrix.flip A)) (readMat A)

def test {H : ZM n n} (X : Fast H) (E R : ZM n n) :=
  agrees (diff X (square E)) (readMat R) && strong R

theorem strict_of {H E R : ZM n n} {X : Fast H} (h : test X E R = true) : strict H E = true := by
  rw [test,Bool.and_eq_true] at h
  rw [strict,eq h.1]
  exact h.2

theorem positive {H E R : ZM n n} {X : Fast H} (h : test X E R = true)
    (x : Cube n → ℝ) (hx : ∃ i, 0 < x i) : 0 < bil x H x :=
  strict_pos (strict_of h) x hx

end
end Theory.KitaevCut.PackForm
