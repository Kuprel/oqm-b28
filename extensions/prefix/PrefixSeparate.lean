import PrefixChain

/-!
# Local anticommutation across any separating cut
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Shifts (f : ∀ n, ℕ → Mat n) :=
  ∀ n i, f (n+1) (i+1) = up (f n i)

variable {f : ∀ n, ℕ → Mat n}

theorem Shifts.first (h : Shifts f) (hi : 0 < i) (hin : i ≤ n) :
    Opp (T n) (f n i) := by
  cases n with
  | zero => omega
  | succ n =>
    cases i with
    | zero => omega
    | succ i => rw [h];exact top_opp _

theorem Shifts.spin (h : Shifts f) (hij : i < j) (hjn : j ≤ n) :
    Opp (spin n i) (f n j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [spin_start];exact h.first hij hjn
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [spin_next,h]
        exact (ih (Nat.lt_of_succ_lt_succ hij) (Nat.le_of_succ_le_succ hjn)).extend

theorem Shifts.front (h : Shifts f) (t : ℝ) (hij : i < j) (hjn : j ≤ n) :
    Opp (front t n i) (f n j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    have hh := h.first (Nat.zero_le i |>.trans_lt hij) hjn
    cases i with
    | zero => rw [front_start];exact hh.scale t
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have he := Nat.lt_of_succ_lt_succ hij
        have hn := Nat.le_of_succ_le_succ hjn
        have ha : Opp (up (front t n i)) (f (n+1) (j+1)) := by
          rw [h];exact (ih he hn).extend
        have hb : Opp (edge (T n)) (f (n+1) (j+1)) := by
          rw [h];exact (h.first ((Nat.zero_le i).trans_lt he) hn).lower
        rw [front_next]
        exact ((hh.scale t).plus ha).minus (hb.scale _)

theorem spin_shifts : Shifts spin := spin_next
theorem rest_shifts (t : ℝ) : Shifts (rest t) := rest_next t

theorem opp_inner {A B : Mat n} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (h : Opp A B) (u : Cube n → ℝ) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ u) = 0 := by
  have e := congrArg (fun M => u ⬝ᵥ (M *ᵥ u)) (show A*B+B*A=0 from h)
  simp only [add_mulVec,zero_mulVec,← mulVec_mulVec,dotProduct_add,dotProduct_zero] at e
  rw [symm_dot ha,symm_dot hb u,dotProduct_comm (B *ᵥ u)] at e
  linarith only [e]

end
end Theory.KitaevCut.Prefix
