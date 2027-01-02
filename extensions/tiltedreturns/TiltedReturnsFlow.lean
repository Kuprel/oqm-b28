import InsertionsPolynomial

/-! Two directed weights. Reversal exchanges them. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def gain (a b : ℝ) (u : Config n) (j : Site n) : ℝ :=
  if u.1 (j+1) = 0 then a else b

def stay (a b : ℝ) (u : Config n) (j : Site n) : ℝ :=
  if u.1 j = 0 then 0 else a+b

def mark (a b : ℝ) (n : ℕ) : Table n :=
  Matrix.of fun u v => (n+3:ℝ)⁻¹ * ∑ j : Site n,
    ((if u = v then stay a b u j else 0) + if turn j u = v then gain a b u j else 0)

def walk (a b : ℝ) (n : ℕ) := mat 0 n + mark a b n

theorem gain_back (a b : ℝ) (u : Config n) (j : Site n) :
    gain a b (turn j u) j = gain b a u j := by
  have ht : (turn j u).1 (j+1) = u.1 (j+1)+1 := by
    change flip (j+1+1) (flip (j+1) u.1) (j+1) = _
    rw [flip_other (two_hits j).2.2.symm,flip_same]
  rw [gain,gain,ht]
  generalize u.val (j+1) = w
  fin_cases w <;> simp

theorem reverse_mark (a b : ℝ) (n : ℕ) : (mark a b n)ᵀ = mark b a n := by
  ext u v
  rw [transpose_apply,mark,mark,of_apply,of_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · by_cases hv : u = v
    · subst v
      simp [stay,add_comm]
    · rw [ite_eq_right hv,ite_eq_right (Ne.symm hv)]
  · by_cases he : turn j u = v
    · subst v
      rw [turn_twice,ite_eq_left rfl,ite_eq_left rfl,gain_back]
    · have hf : turn j v ≠ u := by
        intro h
        exact he (h ▸ turn_twice j v)
      rw [ite_eq_right he,ite_eq_right hf]

theorem reverse_walk (a b : ℝ) (n : ℕ) : (walk a b n)ᵀ = walk b a n := by
  rw [walk,walk,transpose_add,symmetric,reverse_mark]

theorem mark_action (a b : ℝ) (x : Config n → ℝ) (u : Config n) :
    (mark a b n *ᵥ x) u =
    (n+3:ℝ)⁻¹ * ∑ j : Site n, (stay a b u j * x u + gain a b u j * x (turn j u)) := by
  simp only [mulVec,dotProduct,mark,of_apply,mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

end
end Theory.KitaevPauli.Ring.TiltedReturns
