import PropagationLayer

/-!
# Removing a fixed prefix from the square

The correction is bounded above and below entrywise using only
adjacent flips. The number of terms grows with the prefix length.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

noncomputable def strip (t r : ℝ) : (n : ℕ) → ℕ → Mat n
  | 0,_ => 0
  | _+1,0 => 0
  | n+1,m+1 => layer t r n + dup (strip t t n m)

def field (t r : ℝ) (i : ℕ) := if i = 0 then r else t

theorem field_pos (ht : 0 < t) (hr : 0 < r) (i : ℕ) : 0 < field t r i := by
  unfold field;split <;> assumption

theorem strip_zero (t r : ℝ) (n : ℕ) : strip t r n 0 = 0 := by cases n <;> rfl

theorem strip_nn (ht : 0 < t) (hr : 0 ≤ r) (n m : ℕ) :
    ∀ x y, 0 ≤ strip t r n m x y := by
  induction n generalizing r m with
  | zero => exact fun _ _ => le_rfl
  | succ n ih =>
    cases m with
    | zero => exact fun _ _ => le_rfl
    | succ m =>
      rw [strip]
      have h := dup_le (A := (0 : Mat n)) (B := strip t t n m) (ih ht.le _)
      rw [dup_zero] at h
      intro x y
      exact add_nonneg ((mul_nonneg (by positivity) (edge_nonneg _ _ _ _)).trans
        (layer_ge ht r n x y)) (h x y)

theorem strip_lower (ht : 0 < t) (hr : 0 ≤ r) (hi : i < m) (hm : m < n) :
    ∀ x y, (2*field t r i) * edge n i x y ≤ strip t r n m x y := by
  induction n generalizing r i m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [strip]
      cases i with
      | zero =>
        have h := dup_le (A := (0 : Mat n)) (B := strip t t n m) (strip_nn ht ht.le n m)
        rw [dup_zero] at h
        exact fun x y => (layer_ge ht r n x y).trans (le_add_of_nonneg_right (h x y))
      | succ i =>
        have g := ih ht.le (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hm)
        have h := dup_le (A := (2*field t t i) • edge n i) (B := strip t t n m) g
        rw [dup_scale,← edge_step] at h
        have e : field t t i = field t r (i+1) := by simp [field]
        rw [e] at h
        intro x y
        have z := (mul_nonneg (by positivity) (edge_nonneg _ _ _ _)).trans (layer_ge ht r n x y)
        exact (h x y).trans (le_add_of_nonneg_left z)

def envelope (n i : ℕ) : Mat n := 1 + edge n i + edge n (i+1)

theorem envelope_step (n i : ℕ) : dup (envelope n i) = envelope (n+1) (i+1) := by
  rw [envelope,dup_add,dup_add,dup_one,← edge_step,← edge_step,envelope]

theorem envelope_sum (n m : ℕ) :
    ∑ i ∈ Finset.range (m+1), envelope (n+1) i =
    envelope (n+1) 0 + dup (∑ i ∈ Finset.range m, envelope n i) := by
  rw [Finset.sum_range_succ',add_comm _ (envelope (n+1) 0)]
  congr 1
  induction m with
  | zero => simp [dup_zero]
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,dup_add,← ih,envelope_step]

theorem strip_upper (ht : 0 < t) (hrt : r ≤ t) (hm : m < n) :
    ∀ x y, strip t r n m x y ≤
      ((4*(1+t)) • (∑ i ∈ Finset.range m, envelope n i)) x y := by
  induction n generalizing r m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => simp [strip_zero]
    | succ m =>
      rw [strip,envelope_sum,smul_add,← dup_scale]
      intro x y
      exact add_le_add (layer_le ht hrt n x y)
        (dup_le (ih le_rfl (Nat.lt_of_succ_lt_succ hm)) x y)

end
end Theory.KitaevCut.Propagation
