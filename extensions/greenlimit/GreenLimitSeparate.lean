import GreenLimitApprox

/-!
# Quantitative separation for the two normalized responses
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

theorem lower_response (hn : 10^130 ≤ n+3) (hs : Green.Supported w)
    (hw : Green.op (9/20) n *ᵥ w = ((n+3:ℕ):ℝ) • product n) :
    4.3342 * (product n ⬝ᵥ product n) < w ⬝ᵥ product n := by
  have e := abs_le.mp (response_error (Or.inl rfl) hn hw (b := 5/11) (Or.inl rfl))
  have f := abs_le.mp (response_error (Or.inl rfl) hn hw (b := 1/2) (Or.inr rfl))
  rw [means.1] at e
  rw [means.2] at f
  have hN : 0 < ((n+3:ℕ):ℝ) := by positivity
  apply lt_of_mul_lt_mul_left _ hN.le
  linarith only [e.1,e.2,f.1,f.2,affine_pair hs,self_pair hw,mul_pos hN (product_pos n)]

theorem upper_response (hn : 10^130 ≤ n+3)
    (hw : Green.op (5/11) n *ᵥ w = ((n+3:ℕ):ℝ) • product n) :
    w ⬝ᵥ product n < 4.3104 * (product n ⬝ᵥ product n) := by
  have e := abs_le.mp (response_error (Or.inr rfl) hn hw (b := 5/11) (Or.inl rfl))
  rw [means.1] at e
  have hN : 0 < ((n+3:ℕ):ℝ) := by positivity
  apply lt_of_mul_lt_mul_left _ hN.le
  linarith only [e.1,e.2,self_pair hw,mul_pos hN (product_pos n)]

def response (c : ℝ) (G : Green.Mat n) : Green.Vec n :=
  (((n+3:ℕ):ℝ)/c) • keep (G *ᵥ product n)

theorem response_ok (c : ℝ) (G : Green.Mat n) : Green.Supported (response c G) := by
  intro x hx
  rw [response,Pi.smul_apply,keep_ok _ x hx,smul_zero]

theorem response_equation (hp : Green.Source P) (hg : Green.Resolvent a P G)
    (hc : 0 < c) (he : keep (P *ᵥ product n) = c • product n) :
    Green.op a n *ᵥ response c G = ((n+3:ℕ):ℝ) • product n := by
  rw [response,mulVec_smul,right_action hp hg,he,smul_smul,div_mul_cancel₀ _ hc.ne']

theorem response_order (hc : 0 < c) (h : Green.Dominates G H t) :
    response c G ⬝ᵥ product n ≤ t * (response c H ⬝ᵥ product n) := by
  rw [dotProduct_comm,dotProduct_comm (response c H),response,response,dotProduct_smul,
    dotProduct_smul,keep_dot (product_ok _),keep_dot (product_ok _),
    smul_eq_mul,smul_eq_mul,mul_left_comm t]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : negative i
  · by_cases hj : negative j
    · have he := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (h i j hi hj) (product_nonneg n j)) (product_nonneg n i)
      exact he.trans_eq (by ring)
    simp only [product_ok _ j hj,mul_zero,le_refl]
  simp only [product_ok _ i hi,zero_mul,mul_zero,le_refl]

end
end Theory.KitaevPauli.Ring.GreenLimit
