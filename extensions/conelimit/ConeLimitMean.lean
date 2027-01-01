import ConeLimitProduct

/-!
# One-bit averages and the cost of restricting to odd parity
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

def avg (f : Bits N → ℝ) : ℝ := ∑ x, weight x * f x

theorem flip_sum (i : Fin N) (f : Bits N → ℝ) :
    ∑ x, f (flip i x) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i)) _ _ fun _ => rfl

theorem parity_sq (x : Bits N) : paritySign x * paritySign x = 1 := by
  rw [paritySign,← Finset.prod_mul_distrib]
  simp only [neg_mul_neg,z_sq,Finset.prod_const_one]

theorem full_size (N : ℕ) [NeZero N] :
    ∑ x : Bits N, weight x ≤ 5 * nsq (trial N) := by
  let h := fun x => ‖trial N x‖^2
  have aux (x : Bits N) : weight x ≤ h x + 4*h (flip 0 x) := by
    dsimp only [h]
    rw [norm_trial,norm_trial]
    by_cases hx : negative x
    · rw [ite_eq_left hx]
      refine le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)
      split
      · exact (weight_pos _).le
      exact le_rfl
    have hf : negative (flip 0 x) := by
      rw [negative,parity_flip]
      have h' := parity_sq x
      unfold negative at hx
      have h1 : (paritySign x - 1) * (paritySign x + 1) = 0 := by nlinarith only [h']
      rcases mul_eq_zero.mp h1 with a|a
      · linarith only [a]
      exact False.elim (hx (by linarith only [a]))
    rw [ite_eq_right hx,ite_eq_left hf,zero_add,weight_flip]
    have h0 := weight_pos x
    have hi : 1 ≤ 4 * factor (x 0)^2 := by
      unfold factor
      split <;> norm_num
    rw [← mul_assoc]
    exact le_mul_of_one_le_left h0.le hi
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => aux i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,flip_sum 0 h] at e
  change _ ≤ 5 * ∑ x, h x
  linarith only [e]

/-- Integrating one variable has a two-term proof by toggling that bit. -/
theorem average_one (i : Fin N) (f : Bits N → ℝ) (hf : ∀ x, f (flip i x) = f x)
    (p : Fin 2 → ℝ) (a : ℝ)
    (hp : ∀ d, p d - a + factor d^2 * (p (d+1) - a) = 0) :
    avg (fun x => p (x i) * f x) = a * avg f := by
  let g := fun x => weight x * ((p (x i)-a) * f x)
  have aux (x : Bits N) : g x + g (flip i x) = 0 := by
    dsimp only [g]
    rw [weight_flip,flip_same,hf]
    linear_combination weight x * f x * hp (x i)
  have hz : (∑ x, g x) = 0 := by
    have h : (∑ x, (g x + g (flip i x))) = 0 :=
      Finset.sum_eq_zero fun x _ => aux x
    rw [Finset.sum_add_distrib,flip_sum] at h
    linarith
  rw [← sub_eq_zero,← hz]
  simp only [avg,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold g;ring

theorem average_z (i : Fin N) (f : Bits N → ℝ) (hf : ∀ x, f (flip i x) = f x) :
    avg (fun x => z (x i) * f x) = -(3/5) * avg f := by
  apply average_one i f hf z
  intro d
  fin_cases d <;> norm_num [factor,z]

theorem average_factor (i : Fin N) (f : Bits N → ℝ) (hf : ∀ x, f (flip i x) = f x) :
    avg (fun x => factor (x i) * f x) = (4/5) * avg f := by
  apply average_one i f hf factor
  intro d
  fin_cases d <;> norm_num [factor]

end
end Theory.KitaevPauli.Ring.ConeLimit
