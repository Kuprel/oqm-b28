import ResetPositive

/-!
# Removing an idle step from the limiting eigenvector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable {u v : Vec n} {P : Table n}

def stay (P : Table n) (c : ℝ) := (1+c)⁻¹ • (1+P)

theorem stay_nonneg (hp : ∀ i j, 0 ≤ P i j) (hc : 0 ≤ c) (i j : Config n) :
    0 ≤ stay P c i j := by
  rw [stay,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply]
  exact mul_nonneg (by positivity) (add_nonneg (by split <;> norm_num) (hp i j))

theorem stay_symm (hs : Pᵀ = P) (c : ℝ) : (stay P c)ᵀ = stay P c := by
  rw [stay,transpose_smul,transpose_add,transpose_one,hs]

theorem stay_iff (hc : 0 ≤ c) :
    stay P c *ᵥ v = v ↔ P *ᵥ v = c • v := by
  rw [stay,smul_mulVec,add_mulVec,one_mulVec,inv_smul_eq_iff₀ (by positivity : 1+c ≠ 0),
    add_smul,one_smul,add_right_inj]

theorem stay_fixed (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (hc : 0 ≤ c)
    (h : stay P c *ᵥ (stay P c *ᵥ v) = v) :
    P *ᵥ v = c • v := by
  let d := stay P c *ᵥ v - v
  have hd : stay P c *ᵥ d = -d := by unfold d; rw [mulVec_sub,h,neg_sub]
  rw [stay,smul_mulVec,add_mulVec,one_mulVec,inv_smul_eq_iff₀ (by positivity : 1+c ≠ 0)] at hd
  have hneg : P *ᵥ d = (-(c+2)) • d := by
    funext i
    have hi := congrFun hd i
    simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
    linarith only [hi]
  exact (stay_iff hc).mp (sub_eq_zero.mp (no_reverse hu hp hs he hc hneg))

theorem stay_limit (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (hc : 0 ≤ c) :
    ∃ v : Vec n, ((∀ i, 0 < v i) ∧ P *ᵥ v = c • v) ∧
      Tendsto (fun k : ℕ => (stay P c)^(2*k) *ᵥ flat n) atTop (𝓝 v) := by
  have hp' := stay_nonneg hp hc
  have hs' := stay_symm hs c
  have he' := (stay_iff hc).mpr he
  exact ⟨_,⟨endVec_pos hu hp' hs' he',
    stay_fixed hu hp hs he hc (endVec_fixed hu hp' hs' he' _)⟩,
    tendsto_even hu hp' hs' he' _⟩

end
end Theory.KitaevPauli.Ring.Reset
