import PathGapEnergy

/-!
# A peak bound adapted to the number of successes
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def offset (i k : ℕ) (x : ℝ) : ℝ := (i:ℝ) - ((k:ℝ)+i)*x

def weighted (i k : ℕ) (a x : ℝ) := profile i k x * exp (a * offset i k x ^ 2)

theorem weighted_diff (i k : ℕ) (a : ℝ) : Differentiable ℝ (weighted i k a) := by
  unfold weighted offset profile
  fun_prop

theorem weighted_slope (i k : ℕ) (a x : ℝ) :
    x*(1-x) * deriv (weighted i k a) x =
    weighted i k a x * offset i k x * (1-2*a*((k:ℝ)+i)*x*(1-x)) := by
  have he := ((hasDerivAt_id' x).const_mul ((k:ℝ)+i)).const_sub (i:ℝ)
  have hd := (profile_diff i k x).hasDerivAt.mul (((he.pow 2).const_mul a).exp)
  rw [show deriv (weighted i k a) x = _ from hd.deriv,weighted]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  unfold offset
  linear_combination exp (a * ((i:ℝ) - ((k:ℝ)+i)*x)^2) * profile_slope i k x

theorem peak_near (hx : x ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hm : ((k:ℝ)+i)*p = i) (ha : 0 ≤ a)
    (hl : 2*a*((k:ℝ)+i)*x ≤ 1) (hr : 2*a*i ≤ 1) :
    profile i k x * exp (a * offset i k x ^ 2) ≤ profile i k p := by
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ weighted i k a t :=
    mul_nonneg (profile_nonneg _ _ ht) (exp_nonneg _)
  have he : 2*a*((k:ℝ)+i)*p ≤ 1 := by rw [mul_assoc,hm]; exact hr
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : t ≤ x ∨ t ≤ p) :
      0 ≤ 1-2*a*((k:ℝ)+i)*t*(1-t) := by
    have hd : 0 ≤ 2*a*((k:ℝ)+i) := by positivity
    have hl' : 2*a*((k:ℝ)+i)*t ≤ 1 := h.elim
      (fun l => (mul_le_mul_of_nonneg_left l hd).trans hl)
      (fun l => (mul_le_mul_of_nonneg_left l hd).trans he)
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (mul_nonneg hd ht.1)
      (sub_le_self 1 ht.1)).trans hl')
  suffices weighted i k a x ≤ weighted i k a p by simpa [weighted,offset,hm] using this
  have hd := weighted_diff i k a
  rcases le_total x p with h|h
  · have hu : MonotoneOn (weighted i k a) (Icc 0 p) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
        hd.differentiableOn
      rw [interior_Icc]
      intro t ht
      have ht1 := ht.2.trans_le hp.2
      have htt : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht1.le⟩
      apply nonneg_of_mul_nonneg_right _ (mul_pos ht.1 (sub_pos.mpr ht1))
      rw [weighted_slope]
      exact mul_nonneg (mul_nonneg (hn t htt) (sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ (k:ℝ)+i)).trans hm.le)))
        (hb t htt (Or.inr ht.2.le))
    exact hu ⟨hx.1,h⟩ ⟨hp.1,le_rfl⟩ h
  have hu : AntitoneOn (weighted i k a) (Icc p x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn
    rw [interior_Icc]
    intro t ht
    have ht1 := ht.2.trans_le hx.2
    have ht0 := hp.1.trans_lt ht.1
    have htt : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le,ht1.le⟩
    apply nonpos_of_mul_nonpos_right _ (mul_pos ht0 (sub_pos.mpr ht1))
    rw [weighted_slope]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hn t htt)
      (sub_nonpos.mpr (hm.ge.trans (mul_le_mul_of_nonneg_left ht.1.le (by positivity)))))
      (hb t htt (Or.inl ht.2.le))
  exact hu ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

end
end Theory.KitaevPauli.Ring.Central
