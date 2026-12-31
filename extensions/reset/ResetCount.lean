import ResetPower

/-!
# Counting ordinary, marked and idle moves before a projection
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

abbrev Counts (n : ℕ) := Config n → ℕ[X]

noncomputable def walk (n : ℕ) : ℕ → Counts n
  | 0, _ => 1
  | k+1, x => walk n k x +
      ∑ j : Fin (n+3), advance (x.1 j) (walk n k x) (walk n k (turn j x))

def insertMark (u : Counts n) : Counts n := fun x =>
  ∑ j : Fin (n+3), if x.1 j = 0 then 0 else u x + u (turn j x)

def atPoint (s : ℝ) (u : Counts n) : Vec n := fun x => Survival.value s (u x)

theorem value_add (s : ℝ) (u v : ℕ[X]) :
    Survival.value s (u+v) = Survival.value s u + Survival.value s v := by
  simp only [Survival.value,Polynomial.map_add,eval_add]

theorem value_mul (s : ℝ) (u v : ℕ[X]) :
    Survival.value s (u*v) = Survival.value s u * Survival.value s v := by
  simp only [Survival.value,Polynomial.map_mul,eval_mul]

theorem walk_eval (s : ℝ) (n k : ℕ) : atPoint s (walk n k) = reach s n k := by
  induction k with
  | zero => ext; simp [atPoint,walk,reach,flat,Survival.value]
  | succ k ih =>
    have aux : reach s n (k+1) = reach s n k + kernel s n *ᵥ reach s n k := by
      rw [reach,pow_succ',← mulVec_mulVec,add_mulVec,one_mulVec]; rfl
    rw [aux,← ih]
    funext x
    rw [Pi.add_apply,kernel_row]
    unfold atPoint
    rw [walk,value_add,value_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => advance_value _ _ _ _)

theorem insert_eval (s : ℝ) (u : Counts n) :
    atPoint s (insertMark u) = extra n *ᵥ atPoint s u := by
  funext x
  rw [extra_row]
  unfold atPoint insertMark
  rw [value_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold part
  split
  · simp [Survival.value]
  rw [value_add]
  ring

end
end Theory.KitaevPauli.Ring.Reset
