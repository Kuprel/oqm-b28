import MomentPair

/-!
# A positive semidefinite shift of the squared charge
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

def height (t : ℝ) : ℝ := 8 + 6*t + t^2

def step (t : ℝ) (n : ℕ) : Mat n :=
  (((n:ℝ)+1) * height t) • 1 - arm t n * arm t n

theorem antiform {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ v) (v : ι → ℝ) :
    -(v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  let w := fun i => |v i|
  have h : -(v ⬝ᵥ (A *ᵥ v)) ≤ w ⬝ᵥ (A *ᵥ w) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hh := neg_le_abs (v i * (A i j * v j))
    rwa [abs_mul,abs_mul (A i j),abs_of_nonneg (ha i j)] at hh
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp only [w,dotProduct,← pow_two,sq_abs]
  linarith only [h,hb w,hw]

theorem cross_bound {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hs : Aᵀ = A) (h : A*A = 1) (x y : ι → ℝ) :
    -(2 * (x ⬝ᵥ (A *ᵥ y))) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have h₁ := dot_self_nonneg (x+A *ᵥ y)
  have h₂ : A *ᵥ y ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ y := by
    rw [symm_dot hs,mulVec_mulVec,h,one_mulVec]
  simp only [add_dotProduct,dotProduct_add,h₂,dotProduct_comm (A *ᵥ y) x] at h₁
  linarith only [h₁]

theorem energy_height (ht : 0 < t) (v : Cube n → ℝ) :
    q (arm t n) v ≤ ((n:ℝ)+1) * height t * (v ⬝ᵥ v) := by
  induction n with
  | zero =>
    rw [arm_zero,q,smul_mulVec,one_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,height]
    push_cast
    nlinarith [dot_self_nonneg v, mul_nonneg ht.le (dot_self_nonneg v)]
  | succ n ih =>
    obtain ⟨Y,h⟩ := has_site ht n
    let x := v ∘ Sum.inl
    let y := v ∘ Sum.inr
    have hx := dot_self_nonneg x
    have ha := antiform h.jpos h.jle y
    have hc := cross_bound h.tsym h.tsq x y
    rw [arm_succ]
    erw [q_P h 1 v, dot_sum v v]
    have h₁ := ih x
    have h₂ := ih y
    unfold height at *
    push_cast
    linarith! only [h₁,h₂,ha,hx,mul_nonneg ht.le hx,mul_le_mul_of_nonneg_left hc ht.le]

theorem step_symm (ht : 0 < t) (n : ℕ) : (step t n)ᵀ = step t n := by
  obtain ⟨Y,h⟩ := has_site ht n
  simp only [step,transpose_sub,transpose_mul,transpose_smul,transpose_one,h.dsym]

theorem step_form (ht : 0 < t) (x : Cube n → ℝ) :
    x ⬝ᵥ (step t n *ᵥ x) = ((n:ℝ)+1) * height t * (x ⬝ᵥ x) - q (arm t n) x := by
  obtain ⟨_,h⟩ := has_site ht n
  rw [step,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,q_eq h.dsym]

theorem step_pos (ht : 0 < t) (x : Cube n → ℝ) :
    0 ≤ x ⬝ᵥ (step t n *ᵥ x) := by
  rw [step_form ht]
  exact sub_nonneg.mpr (energy_height ht x)

end
end Theory.KitaevCut.Walk
