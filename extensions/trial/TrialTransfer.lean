import TrialLine

/-!
A finite auxiliary space gives trial families by prepending a bit.
An extra label restores the norm after rounding the matrices.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial
open Matrix Finset
open scoped MatrixOrder
noncomputable section

abbrev Sq (ι : Type) := Matrix ι ι ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e c δ : ℝ} {n : ℕ}
variable {A B C X Y U V : Sq ι}

def swap (A B X : Sq ι) := Aᵀ * X * B + Bᵀ * X * A

def Trials (e : ℝ) (n : ℕ) (X Y U : Sq ι) (c : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : (ι → ℝ) → κ → Cube n → ℝ),
    (∀ x y, ∑ j, f x j ⬝ᵥ f y j = x ⬝ᵥ y) ∧
    (∀ x y, ∑ j, f x j ⬝ᵥ (T n *ᵥ f y j) = x ⬝ᵥ (X *ᵥ y)) ∧
    (∀ x y, ∑ j, f x j ⬝ᵥ (J n *ᵥ f y j) = x ⬝ᵥ (Y *ᵥ y)) ∧
    (∀ x, ∑ j, q (D e n) (f x j) ≤ c*(x ⬝ᵥ x) + x ⬝ᵥ (U *ᵥ x))

theorem zero (ι : Type) [Fintype ι] [DecidableEq ι] (e : ℝ) :
    Trials e 0 (1 : Sq ι) 1 0 ((e-1)^2) := by
  refine ⟨ι, inferInstance, fun x j _ => x j, ?_, ?_, ?_, ?_⟩
  · intro x y
    change ∑ j, (fun _ : Unit => x j) ⬝ᵥ (fun _ => y j) = x ⬝ᵥ y
    simp [dotProduct]
  · intro x y
    simp only [T, one_mulVec]
    change ∑ j, (fun _ : Unit => x j) ⬝ᵥ (fun _ => y j) = x ⬝ᵥ y
    simp [dotProduct]
  · intro x y
    simp only [J, one_mulVec]
    change ∑ j, (fun _ : Unit => x j) ⬝ᵥ (fun _ => y j) = x ⬝ᵥ y
    simp [dotProduct]
  · intro x
    simp only [q, D, smul_mulVec, one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      zero_mulVec, dotProduct_zero, add_zero]
    change ∑ j, (e-1)*((e-1)*((fun _ : Unit => x j) ⬝ᵥ (fun _ => x j))) ≤ _
    simp [dotProduct, ← mul_sum, sq, mul_assoc]

omit [DecidableEq ι] in
theorem congruent (A X B : Sq ι) (x y : ι → ℝ) :
    x ⬝ᵥ (Aᵀ * X * B) *ᵥ y = (A *ᵥ x) ⬝ᵥ (X *ᵥ (B *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

theorem gram_of (h : ∀ x : ι → ℝ,
    0 ≤ x ⬝ᵥ ((1 - Aᵀ*A - Bᵀ*B) *ᵥ x)) :
    ∃ C : Sq ι, ∀ x y : ι → ℝ,
      (A *ᵥ x) ⬝ᵥ (A *ᵥ y) + (B *ᵥ x) ⬝ᵥ (B *ᵥ y) + (C *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ y := by
  let R := 1 - Aᵀ*A - Bᵀ*B
  have hp : R.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => by simpa only [star_trivial] using h x⟩
    simp [IsHermitian, R, conjTranspose_eq_transpose_of_trivial]
  let C := CFC.sqrt R
  have hs : Cᵀ = C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg R).posSemidef.isHermitian
  have eq : Cᵀ*C = R := by rw [hs]; exact CFC.sqrt_mul_sqrt_self R hp.nonneg
  refine ⟨C, fun x y => ?_⟩
  have m (Q : Sq ι) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ (Qᵀ*Q) *ᵥ y := by
    simpa only [one_mul, mul_one, one_mulVec] using (congruent Q 1 Q x y).symm
  rw [m, m B, m C, eq]
  simp only [R, sub_mulVec, one_mulVec, dotProduct_sub]
  ring

omit [DecidableEq ι] in
private theorem offdiag {κ : Type} [Fintype κ]
    (f : (ι → ℝ) → κ → Cube n → ℝ)
    (A B C : Sq ι) (P : Sq (Cube n))
    (h : ∀ x y, ∑ j, f x j ⬝ᵥ (P *ᵥ f y j) = x ⬝ᵥ X *ᵥ y) (x y : ι → ℝ) :
    let g := fun (t : ι → ℝ) => Sum.elim
      (fun j => Sum.elim (f (A *ᵥ t) j) (f (B *ᵥ t) j))
      (fun j => Sum.elim (f (C *ᵥ t) j) (0 : Cube n → ℝ))
    ∑ j, g x j ⬝ᵥ ((fromBlocks 0 P P 0) *ᵥ g y j) = x ⬝ᵥ (swap A B X *ᵥ y) := by
  dsimp
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_mulVec, dot_sum, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero, dotProduct_zero, zero_dotProduct, mulVec_zero,
    sum_add_distrib, sum_const_zero, h, swap, add_mulVec, dotProduct_add, congruent]

def charge (e : ℝ) (A B X Y : Sq ι) (x : ι → ℝ) : ℝ :=
  4*((1+e)*((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) - (B *ᵥ x) ⬝ᵥ Y *ᵥ (B *ᵥ x)) +
    e^2 * (x ⬝ᵥ x) - 4*e*((A *ᵥ x) ⬝ᵥ X *ᵥ (B *ᵥ x))

theorem Trials.step (h : Trials e n X Y U c) (he : 0 < e)
    (gram : ∀ x y : ι → ℝ,
      (A *ᵥ x) ⬝ᵥ (A *ᵥ y) + (B *ᵥ x) ⬝ᵥ (B *ᵥ y) + (C *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ y)
    (neg : ∀ x, x ⬝ᵥ (U *ᵥ x) ≤ 0)
    (hδ : ∀ x, charge e A B X Y x + (A *ᵥ x) ⬝ᵥ U *ᵥ (A *ᵥ x) +
      (B *ᵥ x) ⬝ᵥ U *ᵥ (B *ᵥ x) ≤ δ*(x ⬝ᵥ x) + x ⬝ᵥ V *ᵥ x) :
    Trials e (n+1) (swap A B 1) (swap A B X) V (c+δ) := by
  obtain ⟨κ,inst,f,hn,ht,hj,hq⟩ := h
  let g := fun (x : ι → ℝ) => Sum.elim
    (fun j => Sum.elim (f (A *ᵥ x) j) (f (B *ᵥ x) j))
    (fun j => Sum.elim (f (C *ᵥ x) j) (0 : Cube n → ℝ))
  have norm (x y) : ∑ j, g x j ⬝ᵥ g y j = x ⬝ᵥ y := by
    rw [Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr, dot_sum, Sum.elim_comp_inl,
      Sum.elim_comp_inr, zero_dotProduct, sum_add_distrib, hn, add_zero, gram]
  refine ⟨κ ⊕ κ, inferInstance, g, norm, ?_, ?_, ?_⟩
  · exact offdiag f A B C 1 (fun x y => by simp only [one_mulVec, hn])
  · exact offdiag f A B C (T n) ht
  · intro x
    have v := hδ x
    unfold charge at v
    have expand (j) : q (D e (n+1)) (g x j) =
        q (D e n) (g x j ∘ Sum.inl) + q (D e n) (g x j ∘ Sum.inr) +
        4*((1+e)*((g x j ∘ Sum.inr) ⬝ᵥ (g x j ∘ Sum.inr)) -
          (g x j ∘ Sum.inr) ⬝ᵥ J n *ᵥ (g x j ∘ Sum.inr)) +
        e^2*(g x j ⬝ᵥ g x j) -
        4*e*((g x j ∘ Sum.inl) ⬝ᵥ T n *ᵥ (g x j ∘ Sum.inr)) := by
      have a := q_P (site he n) 1 (g x j)
      simp only [one_mul] at a
      exact a
    have zer : q (D e n) 0 = 0 := by simp [q]
    simp only [expand, sum_sub_distrib, sum_add_distrib, ← mul_sum, norm]
    simp only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, zer, dotProduct_zero, mulVec_zero,
      sum_const_zero, add_zero, hn, ht, hj]
    linarith only [hq (A *ᵥ x), hq (B *ᵥ x), hq (C *ᵥ x), v, neg (C *ᵥ x),
      congrArg (fun z : ℝ => c*z) (gram x x)]

omit [DecidableEq ι] in
private theorem quadratic_upper (M : Sq ι) :
    ∃ k : ℝ, ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ x ≤ k * (x ⬝ᵥ x) := by
  refine ⟨∑ i, ∑ j, |M i j|, fun x => ?_⟩
  have coord (i : ι) : x i*x i ≤ x ⬝ᵥ x :=
    single_le_sum (f := fun j => x j*x j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  change ∑ i, x i * (∑ j, M i j*x j) ≤ _
  simp only [mul_sum, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  calc
    _ ≤ |M i j| * |x i*x j| := by rw [← abs_mul, mul_left_comm]; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [coord i,coord j,sq_nonneg (x i+x j)],
      by nlinarith [coord i,coord j,sq_nonneg (x i-x j)]⟩) (abs_nonneg _)

private theorem first_cost (A B X Y V : Sq ι) (e : ℝ) :
    ∃ k : ℝ, ∀ x, charge e A B X Y x + (A *ᵥ x) ⬝ᵥ (0 : Sq ι) *ᵥ (A *ᵥ x) +
      (B *ᵥ x) ⬝ᵥ (0 : Sq ι) *ᵥ (B *ᵥ x) ≤ k*(x ⬝ᵥ x) + x ⬝ᵥ V *ᵥ x := by
  obtain ⟨k,h⟩ := quadratic_upper ((4*(1+e)) • (Bᵀ*1*B) - (4:ℝ) • (Bᵀ*Y*B) -
    (4*e) • (Aᵀ*X*B) - V)
  refine ⟨k+e^2, fun x => ?_⟩
  have m := h x
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, congruent,
    one_mulVec] at m
  simp only [charge, zero_mulVec, dotProduct_zero]
  linarith only [m]

theorem variational [Nonempty ι] {α : ℝ}
    (he : 0 < e) (ha : 0 < α) (hb : α < 1/2) (hr : 1-α = α*(1+e))
    (gram : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ ((1 - Aᵀ*A - Bᵀ*B) *ᵥ x))
    (neg : ∀ x, x ⬝ᵥ (U *ᵥ x) ≤ 0)
    (hδ : ∀ x, charge e A B (swap A B 1) (swap A B (swap A B 1)) x +
      (A *ᵥ x) ⬝ᵥ U *ᵥ (A *ᵥ x) + (B *ᵥ x) ⬝ᵥ U *ᵥ (B *ᵥ x) ≤
      δ*(x ⬝ᵥ x) + x ⬝ᵥ U *ᵥ x) :
    KitaevLimit.densityE α ≤ α^2/2*δ := by
  obtain ⟨C,hC⟩ := gram_of gram
  obtain ⟨k,hk⟩ := first_cost A B 1 1 0 e
  obtain ⟨l,hl⟩ := first_cost A B (swap A B 1) (swap A B 1) U e
  have base := ((zero ι e).step he hC (by simp) hk).step he hC (by simp) hl
  let c := (e-1)^2+k+l-2*δ
  have go (n : ℕ) (hn : 2 ≤ n) :
      Trials e n (swap A B 1) (swap A B (swap A B 1)) U (c+δ*n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [show c + δ * (↑(2:ℕ) : ℝ) = (e-1)^2+k+l by unfold c; push_cast; ring]
      exact base
    | succ n _ ih =>
      rw [show c + δ * (↑(n+1:ℕ) : ℝ) = c+δ*n+δ by push_cast; ring]
      exact ih.step he hC neg hδ
  refine of_ensembles he ha hb hr (c := c) fun n hn => ?_
  obtain ⟨κ,inst,f,norm,_,_,bnd⟩ := go n hn
  let x : ι → ℝ := Pi.single (Classical.arbitrary ι) (1:ℝ)
  have unit : x ⬝ᵥ x = 1 := by simp [x]
  exact ⟨κ, inst, f x, (norm x x).trans unit, (bnd x).trans (by rw [unit, mul_one]; linarith [neg x])⟩

end
end Theory.KitaevCut.Trial
