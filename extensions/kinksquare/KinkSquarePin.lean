import MarkedOverlapMean

/-!
# The constant and the first alternating mode of the pinned operator
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.KinkSquare
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}



def pinned (y : V n) : V n := D 0 n *ᵥ y + (2:ℝ) • (T n *ᵥ y)

def free (y : V n) : V n := -(D 0 n *ᵥ y)

theorem pinned_pair (x y : V n) : x ⬝ᵥ pinned y = pin x y := by
  simp only [pinned,pin,Kink.edge,base,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

theorem pinned_average (y : V (n+1)) : avg n (pinned y) = pinned (avg n y) := by
  have e (x : V n) := pin_dup x y
  have he (x : V n) : x ⬝ᵥ avg n (pinned y) = x ⬝ᵥ pinned (avg n y) := by
    have f := e x
    rw [← pinned_pair,← pinned_pair,adjoint] at f
    linarith only [f]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [dotProduct_sub,he,sub_self]

theorem pinned_zero (y : V 0) : pinned y = y := by
  funext z
  cases z
  have h := pinned_pair (1 : V 0) y
  rw [scalar,pin_zero] at h
  change (1:ℝ) * pinned y () = 1 * y () at h
  simpa only [one_mul] using h

theorem free_zero (y : V 0) : free y = y := by
  funext z
  cases z
  have h : (1 : V 0) ⬝ᵥ free y = base (1 : V 0) y := dotProduct_neg _ _
  rw [scalar,base_zero] at h
  change (1:ℝ) * free y () = 1 * y () at h
  simpa only [one_mul] using h

theorem free_left (x : V (n+1)) : lo (free x) = free (lo x) := by
  change -lo (D 0 (n+1) *ᵥ x) = _
  rw [Dlo,zero_smul,add_zero]
  rfl

theorem free_right (x : V (n+1)) : hi (free x) = pinned (hi x) := by
  change -hi (D 0 (n+1) *ᵥ x) = _
  rw [Dhi,zero_smul,zero_sub,neg_neg]
  rfl

theorem pin_difference (y : V 1) :
    pinned y (Sum.inl ()) - pinned y (Sum.inr ()) =
      -3 * (y (Sum.inl ()) - y (Sum.inr ())) := by
  have hl : lo (pinned y) = -lo y + (2:ℝ) • hi y := by
    have e : D 0 0 *ᵥ lo y = -lo y := neg_eq_iff_eq_neg.mp (free_zero _)
    change lo (D 0 1 *ᵥ y) + (2:ℝ) • lo (T 1 *ᵥ y) = _
    rw [Dlo,e,zero_smul,add_zero,Tlo]
  have hr : hi (pinned y) = -hi y + (2:ℝ) • lo y := by
    change hi (D 0 1 *ᵥ y) + (2:ℝ) • hi (T 1 *ᵥ y) = _
    rw [Dhi,zero_smul,zero_sub,Thi]
    change -pinned (hi y) + (2:ℝ) • lo y = _
    rw [pinned_zero]
  change lo (pinned y) () - hi (pinned y) () = -3 * (lo y () - hi y ())
  rw [hl,hr]
  change (-lo y () + 2 * hi y ()) - (-hi y () + 2 * lo y ()) = _
  ring

theorem pin_weight (r s : ℝ) (y : V n) :
    weight n (r • y + s • pinned y) = (r+s)^2 * weight n y := by
  induction n with
  | zero =>
    rw [weight,weight,pinned_zero]
    change (r * y () + s * y ())^2 = _
    ring
  | succ n ih =>
    rw [weight,weight,avg_add,avg_scale,avg_scale,pinned_average,ih]
    ring

theorem pin_adjacent (r s : ℝ) (y : V n) :
    adjacent n (r • y + s • pinned y) = (r-3*s)^2 * adjacent n y := by
  induction n with
  | zero => rw [adjacent,adjacent,mul_zero]
  | succ n ih =>
    cases n with
    | zero =>
      rw [adjacent,adjacent]
      change ((r * y (Sum.inl ()) + s * pinned y (Sum.inl ())) -
        (r * y (Sum.inr ()) + s * pinned y (Sum.inr ())))^2 / 2 = _
      have h := pin_difference y
      rw [sub_eq_iff_eq_add.mp h]
      ring
    | succ n =>
      rw [adjacent,adjacent,avg_add,avg_scale,avg_scale,pinned_average,ih]
      ring

end
end Theory.KitaevCut.KinkSquare
