import DuoCharge

/-!
# The forward and reverse factors at the empty configuration
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem skew_row (v : Bits (n+3) → ℂ) :
    (skew (n+3) *ᵥ v) (vac n) = -(charge (n+3) 0 *ᵥ v) (vac n) := by
  have h : charge (n+3) 0 = ∑ i, b i := by simp [charge]
  simp [skew_action,h,sum_mulVec,vac,Ring.z,Finset.sum_neg_distrib]

theorem skew_vacuum (n : ℕ) : skew (n+3) *ᵥ Pi.single (vac n) 1 = dress (singles n) := by
  have hv := vacuum_charge n 0
  simp only [mul_zero,sub_zero,Complex.ofReal_one,one_smul] at hv
  rw [← hv]
  funext w
  have he : skew (n+3) (vac n) w = -charge (n+3) 0 (vac n) w := by
    have h := skew_row (n := n) (Pi.single w 1)
    rw [mulVec_single_one,mulVec_single_one] at h
    exact h
  rw [mulVec_single_one,mulVec_single_one]
  change skew _ _ _ = charge _ _ _ _
  have ht := congrArg (fun A : Register (n+3) => A w (vac n)) (skew_star (n+3))
  change (skew (n+3))ᴴ w (vac n) = (-skew (n+3)) w (vac n) at ht
  rw [conjTranspose_apply,he,star_neg,Matrix.neg_apply,← conjTranspose_apply,
    charge_herm (by omega : 2 ≤ n+3)] at ht
  exact neg_injective ht.symm

theorem blade_vacuum (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    blade x y n *ᵥ Pi.single (vac n) 1 = ((2*x:ℝ):ℂ) • dress (singles n) := by
  rw [blade,add_mulVec,smul_mulVec,smul_mulVec,vacuum_charge,skew_vacuum,
    smul_smul,← add_smul,← Complex.ofReal_mul,← Complex.ofReal_add]
  have h : scale x y * (1-2*mid x y) + (x-y) = 2*x := by
    rw [mul_sub,mul_one,mul_left_comm (scale x y) 2,mid_scale hx hy]
    unfold scale
    ring
  rw [h]

theorem blade_row (hx : 0 ≤ x) (hy : 0 ≤ y) (w : Config n → ℝ) :
    (blade x y n *ᵥ dress w) (vac n) = ((2*y * ∑ i, w (point i) : ℝ):ℂ) := by
  rw [blade,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,skew_row,charge_total,charge_total]
  rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  have h := mid_scale hx hy
  generalize (∑ i, w (point i)) = v
  have e : scale x y * (1-2*mid x y) = x+y := by
    rw [mul_sub,mul_one,mul_left_comm (scale x y) 2,h]
    unfold scale
    ring
  rw [← mul_assoc,e]
  ring

end
end Theory.KitaevPauli.Ring.Duo
