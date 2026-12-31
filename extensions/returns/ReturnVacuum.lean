import SurvivalCrossing

/-!
# Two vectors obtained from the empty configuration

The duality sends the vacuum to the constant vector in the real gauge.
The charge gives the indicator of single occupation, up to its scalar.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def vac (n : ℕ) : Bits (n+3) := fun _ => 1

theorem vac_eq (n : ℕ) : vac n = (fun _ => 1) := rfl

def point (i : Fin (n+3)) : Config n :=
  ⟨flip i (vac n),by rw [negative,parity_flip,vac_eq,parity_vacuum]⟩

def singles (n : ℕ) (v : Config n) : ℝ :=
  ∑ i : Fin (n+3), if point i = v then 1 else 0

def dress (v : Config n → ℝ) (w : Bits (n+3)) : ℂ :=
  if h : negative w then (gauge w : ℂ) * (v ⟨w,h⟩ : ℂ) else 0

theorem dress_config (v : Config n → ℝ) (w : Config n) :
    dress v w.1 = (gauge w.1 : ℂ) * (v w : ℂ) := dite_eq_left w.2

theorem dress_sign (v : Config n → ℝ) (w : Config n) :
    (gauge w.1 : ℂ) * dress v w.1 = (v w : ℂ) := by
  rw [dress_config,← mul_assoc,← Complex.ofReal_mul,gauge_sq,Complex.ofReal_one,one_mul]

theorem vacuum_entry (w : Bits (n+3)) :
    dual (n+3) (vac n) w = if negative w then (gauge w : ℂ) else 0 := by
  rw [dual_entry,vac_eq,realEntry,parity_vacuum,gauge_vacuum,character_vacuum]
  by_cases h : negative w
  · have e : (1:ℝ) ≠ paritySign w := by rw [show paritySign w = -1 from h]; norm_num
    rw [ite_eq_right e,ite_eq_left h]
    simp
  have e := (sign_cases w).resolve_right h
  simp [h,e]

theorem vacuum_dual (n : ℕ) :
    dual (n+3) *ᵥ Pi.single (vac n) 1 = dress (fun _ : Config n => 1) := by
  rw [mulVec_single_one]
  funext w
  change dual _ w _ = _
  rw [dual_entry,realEntry_swap,← dual_entry,vacuum_entry]
  by_cases h : negative w <;> simp [dress,h]

theorem dual_total (v : Config n → ℝ) :
    (dual (n+3) *ᵥ dress v) (vac n) = ((∑ w, v w : ℝ) : ℂ) := by
  rw [mulVec,dotProduct,← Fintype.sum_subtype_add_sum_subtype negative,Complex.ofReal_sum]
  have h : (∑ w : {w : Bits (n+3) // ¬negative w},
      dual (n+3) (vac n) w.1 * dress v w.1) = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [vacuum_entry,ite_eq_right w.2,zero_mul]
  rw [h,add_zero]
  apply Finset.sum_congr rfl
  intro w _
  rw [vacuum_entry,ite_eq_left w.2,dress_sign]

theorem charge_row (α : ℝ) (u : Bits (n+3) → ℂ) :
    (charge (n+3) α *ᵥ u) (vac n) =
      ((1-2*α : ℝ) : ℂ) * ∑ i : Fin (n+3), (gauge (point i).1 : ℂ) * u (point i).1 := by
  rw [charge_action,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin (n+3))) _ _ ?_
  intro i
  simp only [Equiv.coe_addRight,b_action,← Complex.ofReal_prod]
  have he (j : Fin (n+3)) :
      ∏ a ∈ Finset.Iio j, Ring.z (vac n a) = gauge (point j).1 := by
    have hk := string_gauge (vac n) j
    have hs : leftSign (vac n) j.val = 1 := by simp [leftSign,vac,Ring.z]
    rw [hs,vac_eq,gauge_vacuum,one_mul] at hk
    apply mul_right_cancel₀ (show gauge (point j).1 ≠ 0 from
      fun h => by simpa [h] using gauge_sq (point j).1)
    exact hk.trans (gauge_sq _).symm
  rw [he]
  have hc : Ring.z (vac n i) = -1 := by simp [vac,Ring.z]
  rw [hc]
  push_cast
  change _ * (_ * u (point (i+1)).1) = _
  ring

theorem charge_total (α : ℝ) (v : Config n → ℝ) :
    (charge (n+3) α *ᵥ dress v) (vac n) =
      (((1-2*α) * ∑ i, v (point i) : ℝ) : ℂ) := by
  simp only [charge_row,dress_sign,Complex.ofReal_mul,Complex.ofReal_sum]

theorem vacuum_charge (n : ℕ) (α : ℝ) :
    charge (n+3) α *ᵥ Pi.single (vac n) 1 =
      ((1-2*α : ℝ) : ℂ) • dress (singles n) := by
  rw [mulVec_single_one]
  funext w
  change charge _ _ w _ = _
  have he : charge (n+3) α (vac n) w = (charge (n+3) α *ᵥ Pi.single w 1) (vac n) := by
    rw [mulVec_single_one]; rfl
  rw [← charge_herm (show 2 ≤ n+3 by omega) α,conjTranspose_apply,he,charge_row,
    Pi.smul_apply,smul_eq_mul]
  have key (i : Fin (n+3)) : (gauge (point i).1 : ℂ) * (Pi.single w 1 : Bits (n+3) → ℂ) (point i).1 =
      (gauge w : ℂ) * (if (point i).1 = w then 1 else 0) := by
    rw [Pi.single_apply]
    split <;> simp_all only [mul_zero]
  simp_rw [key]
  rw [← Finset.mul_sum, Complex.star_def,map_mul,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,map_sum]
  by_cases hw : negative w
  · rw [dress,dite_eq_left hw,singles,Complex.ofReal_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [← Subtype.val_inj]
    split <;> simp
  have hn (i : Fin (n+3)) : (point i).1 ≠ w :=
    fun h => hw (h ▸ (point i).2)
  rw [dress,dite_eq_right hw]
  simp [hn]

end
end Theory.KitaevPauli.Ring.Returns
