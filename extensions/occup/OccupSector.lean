import OccupRows

/-!
# The squared mass in each occupation sector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def sector : ∀ n, (Cube n → ℝ) → ℕ → ℝ :=
  Nat.rec (motive := fun n => (Cube n → ℝ) → ℕ → ℝ)
    (fun u j => if j = 0 then u ⬝ᵥ u else 0)
    (fun _ F u j => F (kept u) j +
      Nat.casesOn (motive := fun _ => ℝ) j 0 (F (added u)))

theorem sector_empty (u : Cube 0 → ℝ) (j : ℕ) :
    sector 0 u j = if j = 0 then u ⬝ᵥ u else 0 := rfl

theorem sector_head (u : Cube (n+1) → ℝ) :
    sector (n+1) u 0 = sector n (kept u) 0 := add_zero _

theorem sector_step (u : Cube (n+1) → ℝ) (j : ℕ) :
    sector (n+1) u (j+1) = sector n (kept u) (j+1) + sector n (added u) j := rfl

theorem sector_vac (u : Cube n → ℝ) :
    sector n u 0 = (u (vac n))^2 := by
  induction n with
  | zero =>
    rw [sector_empty, ite_eq_left rfl]
    have h : (univ : Finset (Cube 0)) = {vac 0} := by
      ext x
      exact iff_of_true (mem_univ _) (mem_singleton.mpr (Subsingleton.elim (α := Unit) x _))
    rw [dotProduct,h,sum_singleton,pow_two]
  | succ n ih =>
    rw [sector_head,ih]
    rfl

theorem sector_nn (u : Cube n → ℝ) (j : ℕ) : 0 ≤ sector n u j := by
  induction n generalizing j with
  | zero => rw [sector_empty]; split; exact dot_self_nonneg _; exact le_rfl
  | succ n ih =>
    cases j with
    | zero => rw [sector_head]; exact ih _ _
    | succ j => rw [sector_step]; exact add_nonneg (ih _ _) (ih _ _)

theorem subtotal (u : Cube n → ℝ) (m : ℕ) :
    (∑ j ∈ range m, sector n u j) ≤ u ⬝ᵥ u := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa only [range_zero,sum_empty] using dot_self_nonneg u
    | succ m => simp [sector_empty]
  | succ n ih =>
    cases m with
    | zero => simpa only [range_zero,sum_empty] using dot_self_nonneg u
    | succ m =>
      have h := ih (kept u) (m+1)
      rw [sum_range_succ'] at h
      rw [sum_range_succ',sector_head,norm_split]
      simp only [sector_step,sum_add_distrib]
      linarith [ih (added u) m]

theorem total (u : Cube n → ℝ) (hm : n < m) :
    (∑ j ∈ range m, sector n u j) = u ⬝ᵥ u := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => simp [sector_empty]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h := ih (kept u) (m := m+1) (by omega)
      rw [sum_range_succ'] at h
      rw [sum_range_succ',sector_head,norm_split]
      simp only [sector_step,sum_add_distrib]
      rw [ih (added u) (by omega)]
      linarith

end
end Theory.KitaevCut.Occup
