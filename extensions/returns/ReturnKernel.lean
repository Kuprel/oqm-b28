import ReturnVacuum

/-!
# Lifting the walk to the full register

The row identity applies to arbitrary real vectors supported on odd
configurations. This lets us use the charge at each finite path length.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def shift (α : ℝ) (n : ℕ) : Register (n+3) :=
  hamiltonian (n+3) α - ((((n+3:ℕ):ℝ)/2 : ℝ) : ℂ) • 1

def step (α : ℝ) (n : ℕ) : Register (n+3) :=
  (-((2*α^2 : ℝ) : ℂ))⁻¹ • shift α n

theorem even_zero (v : Config n → ℝ) (α : ℝ) (w : Bits (n+3)) (hw : ¬negative w) :
    (shift α n *ᵥ dress v) w = 0 := by
  have h : (charge (n+3) α *ᵥ (charge (n+3) α *ᵥ dress v)) w = 0 := by
    apply charge_zero
    intro x hx
    have hp : negative x := by
      by_contra he
      exact hx (propext (iff_of_false he hw))
    apply charge_zero
    intro y hy
    exact dite_eq_right (fun h => hy (propext (iff_of_true h hp)))
  rw [shift,hamiltonian,pow_two,sub_mulVec,smul_mulVec,smul_mulVec,
    ← mulVec_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,h]
  simp [dress,hw]

theorem shifted_row (ha : α ∈ Ioc (0:ℝ) (1/2)) (v : Config n → ℝ) (w : Config n) :
    (gauge w.1 : ℂ) * (shift α n *ᵥ dress v) w.1 =
      ((-2*α^2 * (kernel (parameter α) n *ᵥ v) w : ℝ) : ℂ) := by
  let rule := ringRule ha (show 2 < n+3 by omega) (((n+3:ℕ):ℝ)/2)
  have e := rule.row w.2 (dress v)
  change (gauge w.1 : ℂ) * (shift α n *ᵥ dress v) w.1 =
    (((∑ j, diagonalAt α (w.1 j)) - ((n+3:ℕ):ℝ)/2 : ℝ) : ℂ) *
      ((gauge w.1 : ℂ) * dress v w.1) - ∑ j, (rateAt α (w.1 j) : ℂ) *
        ((gauge (turn j w).1 : ℂ) * dress v (turn j w).1) at e
  rw [e,kernel_row]
  simp only [dress_sign,← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub]
  congr 1
  have he : 2*α^2 * (∑ j, (idle (parameter α) (w.1 j) * v w +
      jump (parameter α) (w.1 j) * v (turn j w))) =
      (((n+3:ℕ):ℝ)/2 - ∑ j, diagonalAt α (w.1 j)) * v w +
        ∑ j, rateAt α (w.1 j)*v (turn j w) := by
    simp only [Finset.mul_sum,mul_add,← mul_assoc,idle_scale ha.1,jump_scale ha.1,
      Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  linarith only [he]

theorem shift_dress (ha : α ∈ Ioc (0:ℝ) (1/2)) (v : Config n → ℝ) :
    shift α n *ᵥ dress v =
      (-((2*α^2 : ℝ) : ℂ)) • dress (kernel (parameter α) n *ᵥ v) := by
  funext w
  by_cases h : negative w
  · let u : Config n := ⟨w,h⟩
    have hn : (gauge w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun he => by
      simpa [he] using gauge_sq w
    apply mul_left_cancel₀ hn
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm (gauge w : ℂ)]
    rw [shifted_row ha v u,dress_sign _ u]
    push_cast
    ring
  rw [even_zero v α w h,Pi.smul_apply]
  simp [dress,h]

theorem step_dress (ha : α ∈ Ioc (0:ℝ) (1/2)) (v : Config n → ℝ) :
    step α n *ᵥ dress v = dress (kernel (parameter α) n *ᵥ v) := by
  have hp := ha.1
  rw [step,smul_mulVec,shift_dress ha,inv_smul_smul₀ (by apply neg_ne_zero.mpr; apply Complex.ofReal_ne_zero.mpr; positivity)]

theorem power_dress (ha : α ∈ Ioc (0:ℝ) (1/2)) (v : Config n → ℝ) (k : ℕ) :
    (step α n)^k *ᵥ dress v = dress ((kernel (parameter α) n)^k *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,ih,step_dress ha]

end
end Theory.KitaevPauli.Ring.Returns
