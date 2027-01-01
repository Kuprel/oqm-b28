import KinkProject

/-!
# Separating nearest and more distant contributions in the signed energy
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.Kink
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

noncomputable def weight : ∀ n, V n → ℝ
  | 0, y => (y ())^2
  | n+1, y => 2 * weight n (avg n y)

noncomputable def adjacent : ∀ n, V n → ℝ
  | 0, _ => 0
  | 1, y => (y (Sum.inl ()) - y (Sum.inr ()))^2 / 2
  | n+2, y => 2 * adjacent (n+1) (avg (n+1) y)

noncomputable def distant : ∀ n, V n → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n+2, y => 2 * distant (n+1) (avg (n+1) y) + pin (high y) (high y)

theorem pin_budget (y : V n) :
    pin y y = weight n y - 3 * adjacent n y + distant n y := by
  induction n with
  | zero =>
    rw [pin_zero,weight,adjacent,distant]
    ring
  | succ n ih =>
    cases n with
    | zero =>
      rw [pin_one,weight,weight,avg,adjacent,distant]
      ring
    | succ n =>
      rw [weight,adjacent,distant,pin_split,ih]
      ring

noncomputable def blocks (f : ∀ m, V m → ℝ) : ∀ n, V n → ℝ
  | 0, _ => 0
  | n+1, u => blocks f n (u ∘ Sum.inl) + f n (u ∘ Sum.inr)

def core {n : ℕ} (u : V n) := (u (vac n))^2 + blocks weight n u

theorem split (u : V n) :
    base u u = core u - 3 * blocks adjacent n u + blocks distant n u := by
  unfold core
  induction n with
  | zero =>
    rw [base_zero,vac,blocks,blocks,blocks]
    ring
  | succ n ih =>
    rw [blocks,blocks,blocks,base_more,pin_budget,ih]
    rw [vac]
    ring!

theorem root {u : V n} (ht : 0 < t) (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) =
      core u - 3 * blocks adjacent n u + blocks distant n u := by
  rw [← split,base]
  have h := pairing ht hu 0 u
  linarith

theorem weight_nonneg (y : V n) : 0 ≤ weight n y := by
  induction n with
  | zero => rw [weight]; exact sq_nonneg _
  | succ n ih => rw [weight]; exact mul_nonneg (by norm_num) (ih _)

theorem mass (u : V n) : (u (vac n))^2 ≤ core u := by
  rw [core,le_add_iff_nonneg_right]
  induction n with
  | zero => rw [blocks]
  | succ n ih => rw [blocks]; exact add_nonneg (ih _) (weight_nonneg _)

end
end Theory.KitaevCut.Kink
