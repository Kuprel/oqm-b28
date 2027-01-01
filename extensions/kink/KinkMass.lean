import KinkBudget

/-!
# Exact squared norms in the three parts
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.Kink
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

noncomputable def rest : ∀ n, V n → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n+2, y => 2 * rest (n+1) (avg (n+1) y) + high y ⬝ᵥ high y

theorem norm_split (y : V (n+1)) :
    y ⬝ᵥ y = 2 * (avg n y ⬝ᵥ avg n y) + high y ⬝ᵥ high y := by
  rw [high,sub_dotProduct,dotProduct_sub,dotProduct_sub,norm,adjoint,
    dotProduct_comm y (dup n _),adjoint]
  ring

theorem sum_pin (y : V n) :
    y ⬝ᵥ y = weight n y + adjacent n y + rest n y := by
  induction n with
  | zero => rw [scalar,weight,adjacent,rest]; ring
  | succ n ih =>
    cases n with
    | zero =>
      rw [byFirst,scalar,scalar,weight,weight,avg,adjacent,rest]
      ring!
    | succ n =>
      rw [weight,adjacent,rest,norm_split,ih]
      ring

theorem sum (u : V n) :
    u ⬝ᵥ u = core u + blocks adjacent n u + blocks rest n u := by
  unfold core
  induction n with
  | zero => rw [scalar,vac,blocks,blocks,blocks]; ring
  | succ n ih =>
    rw [blocks,blocks,blocks,byFirst,ih,sum_pin (u ∘ Sum.inr),vac]
    ring!

theorem adjacent_nonneg (y : V n) : 0 ≤ adjacent n y := by
  induction n with
  | zero => rw [adjacent]
  | succ n ih =>
    cases n with
    | zero => rw [adjacent]; positivity
    | succ n => rw [adjacent]; exact mul_nonneg (by norm_num) (ih _)

theorem rest_nonneg (y : V n) : 0 ≤ rest n y := by
  induction n with
  | zero => rw [rest]
  | succ n ih =>
    cases n with
    | zero => rw [rest]
    | succ n =>
      rw [rest]
      exact add_nonneg (mul_nonneg (by norm_num) (ih _)) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem blocks_nonneg {f : ∀ m, V m → ℝ} (hf : ∀ m y, 0 ≤ f m y) (u : V n) :
    0 ≤ blocks f n u := by
  induction n with
  | zero => rw [blocks]
  | succ n ih => rw [blocks]; exact add_nonneg (ih _) (hf _ _)

theorem core_le (u : V n) : core u ≤ u ⬝ᵥ u := by
  rw [sum]
  exact le_trans (le_add_of_nonneg_right (blocks_nonneg (fun _ _ => adjacent_nonneg _) u))
    (le_add_of_nonneg_right (blocks_nonneg (fun _ _ => rest_nonneg _) u))

end
end Theory.KitaevCut.Kink
