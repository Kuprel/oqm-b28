import OccupHead

/-!
# Differences classified by the number of preceding occupied bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- Scan from the left, skipping empty bits. At the (j+1)-st occupied bit,
compute the first-flip cost on the suffix after that bit. -/
def charge : ∀ n, (Cube n → ℝ) → ℕ → ℝ :=
  Nat.rec (motive := fun n => (Cube n → ℝ) → ℕ → ℝ) (fun _ _ => 0)
    (fun _ F u j => F (kept u) j + Nat.casesOn (motive := fun _ => ℝ)
      j (gap (added u)) (F (added u)))

theorem charge_nil (u : Cube 0 → ℝ) (k : ℕ) : charge 0 u k = 0 := rfl

theorem charge_head (u : Cube (n+1) → ℝ) :
    charge (n+1) u 0 = charge n (kept u) 0 + gap (added u) := rfl

theorem charge_step (u : Cube (n+1) → ℝ) (j : ℕ) :
    charge (n+1) u (j+1) = charge n (kept u) (j+1) + charge n (added u) j := rfl

theorem charge_positive (u : Cube n → ℝ) (k : ℕ) : 0 ≤ charge n u k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    cases k with
    | zero => exact add_nonneg (ih _ _) (gap_nn _)
    | succ k => exact add_nonneg (ih _ _) (ih _ _)

theorem charge_off (u : Cube n → ℝ) (hk : n ≤ k+1) : charge n u k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      have hn : n = 0 := by omega
      subst n
      rw [charge_head,gap_empty,charge_nil,add_zero]
    | succ k =>
      rw [charge_step,ih _ (by omega),ih _ (by omega),add_zero]

def excess (u : Cube n → ℝ) (k : ℕ) :=
  charge n u (2*k) - charge n u (2*k+1)

def alternating (u : Cube n → ℝ) := ∑ j ∈ range n, (-1:ℝ)^j * charge n u j

theorem padded (u : Cube n → ℝ) (hm : n ≤ m) :
    (∑ j ∈ range m, (-1:ℝ)^j * charge n u j) = alternating u := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [sum_range_succ,charge_off u (by omega),mul_zero,add_zero,ih]

theorem in_pairs (u : Cube n → ℝ) (hm : n ≤ 2*m) :
    ∑ k ∈ range m, excess u k = alternating u := by
  rw [← padded u hm]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.mul_succ, sum_range_succ, sum_range_succ,ih]
    rw [pow_succ, pow_mul]
    norm_num [excess]
    ring

end
end Theory.KitaevCut.Occup
