import OneFieldPair

/-!
# The signed value is positive after increasing the field by two
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {u v : Cube n → ℝ}

theorem field_vacuum (ht : 0 < t) (hr : 0 ≤ r)
    (h : Good (changeField t r n i) v s) : t-1 ≤ s := by
  obtain ⟨_,_,g⟩ := site_change ht hr n i
  have hp := h.pos g.neg g.conn (vac n)
  obtain ⟨h1,h2⟩ := vac_row ht n
  have m : D t n (vac n) (vac n) * v (vac n) ≤ (D t n *ᵥ v) (vac n) := by
    change _ ≤ ∑ y, D t n (vac n) y * v y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (vac n))]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y hy =>
      mul_nonneg (h2 y (Finset.ne_of_mem_erase hy)) (h.nonneg y))
  have w : 0 ≤ (spin n i *ᵥ v) (vac n) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (vac_nonneg n i y) (h.nonneg y)
  have e := congrFun h.eig (vac n)
  rw [changeField,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at e
  rw [h1] at m
  exact le_of_mul_le_mul_right (m.trans (e ▸ le_add_of_nonneg_right (mul_nonneg hr w))) hp

theorem cost (ht : 0 < t) (h : Good (changeField t r n i) v s) :
    t-1+r ≤ s * (v ⬝ᵥ (spin n i *ᵥ v)) := by
  have z := lower ht i v
  rw [h.unit,mul_one] at z
  have w := congrArg (fun x => x ⬝ᵥ (spin n i *ᵥ v)) h.eig
  rw [changeField,add_mulVec,smul_mulVec,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,norm,h.unit,mul_one] at w
  linarith only [w,z]

theorem range_bound (ht : 0 < t) (h : Good (changeField t r n i) v 0) :
    r ≤ 1-t := by
  linarith only [cost ht h]

theorem exit_sign (ht : 0 < t) (h : Good (changeField t 2 n i) v s) : 0 < s := by
  have a := field_vacuum ht (by norm_num) h
  have z := dot_self_nonneg (v + spin n i *ᵥ v)
  rw [add_dotProduct,dotProduct_add,dotProduct_add,norm,h.unit,dotProduct_comm (spin n i *ᵥ v)] at z
  by_contra! hs
  have k : -1 ≤ v ⬝ᵥ (spin n i *ᵥ v) := by linarith only [z]
  linarith only [cost ht h,a,ht,mul_le_mul_of_nonpos_left k hs]

end
end Theory.KitaevCut.OneField
