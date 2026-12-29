import TrialInk

/-! The row tests imply the variational estimate. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Ink
open Matrix
noncomputable section
set_option maxHeartbeats 1600000

variable (p q : Ink) (n : ℕ)

def A := (D : ℝ)⁻¹ • p.left.real n
def B := (D : ℝ)⁻¹ • p.right.real n
def V := (D : ℝ)⁻¹ • p.u.real n

theorem dp : (0:ℝ) < D := by
  have h : (0:ℤ) < D := by decide +kernel
  exact_mod_cast h

theorem left_eq : p.left.real n = (D : ℝ) • p.A n := by
  rw [A, smul_inv_smul₀ dp.ne']
theorem right_eq : p.right.real n = (D : ℝ) • p.B n := by
  rw [B, smul_inv_smul₀ dp.ne']
theorem u_eq : p.u.real n = (D : ℝ) • p.V n := by
  rw [V, smul_inv_smul₀ dp.ne']

private theorem rows_transpose (s : ℕ) (a : Block.Code) :
    (E.rows s a true).real n = ((E.rows s a false).real n)ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, E.real, Matrix.of_apply, E.read, Bool.cond_true, Bool.cond_false]

theorem lt_eq : p.lt.real n = (D : ℝ) • (p.A n)ᵀ := by
  rw [← transpose_smul, ← p.left_eq]; exact rows_transpose _ _ _
theorem rt_eq : p.rt.real n = (D : ℝ) • (p.B n)ᵀ := by
  rw [← transpose_smul, ← p.right_eq]; exact rows_transpose _ _ _

def T (p q : Ink) (n : ℕ) := (p.A n)ᵀ * q.B n + (p.B n)ᵀ * q.A n
def J (p q : Ink) (n : ℕ) :=
  (p.A n)ᵀ * T p q n * p.B n + (p.B n)ᵀ * T q p n * p.A n

theorem t_eq : (p.t q).real n = (D : ℝ)^2 • T p q n := by
  rw [t, E.real, E.real, E.real, lt_eq, rt_eq, left_eq, right_eq]
  simp only [T, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, sq]

theorem j_eq : (p.j q).real n = (D : ℝ)^4 • J p q n := by
  rw [j, E.real, E.real, E.real, E.real, E.real, lt_eq, rt_eq, left_eq, right_eq, t_eq, t_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (D : ℝ)*(D : ℝ)^2*D = D^4 by ring]
  simp only [J, Matrix.mul_assoc, smul_add]

theorem gram_ok (h : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ p.gram.real n *ᵥ x) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ ((1 - (p.A n)ᵀ*p.A n - (p.B n)ᵀ*p.B n) *ᵥ x) := by
  have g := h x
  rw [gram, E.real, E.real, E.real, E.real, E.real, E.real, lt_eq, rt_eq, left_eq, right_eq] at g
  simp only [Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, ← smul_sub,
    smul_mulVec, dotProduct_smul, smul_eq_mul] at g
  exact nonneg_of_mul_nonneg_right g (mul_pos dp dp)

theorem neg (small : n ≤ 1024) (x : Fin n → ℝ) : x ⬝ᵥ p.V n *ᵥ x ≤ 0 := by
  have h : ∀ i j : Fin n, |p.env.real n i j| ≤ (2:ℝ)^112 := by
    intro i j
    change |(E.read 112 p.y false i j : ℝ)| ≤ _
    exact_mod_cast E.read_bound 112 p.y false i j
  have b := (abs_le.mp (absolute _ (by positivity) h x)).2
  have m : (n:ℝ) * 2^112 ≤ (D:ℝ)*65536 := by
    have r : (n:ℝ) ≤ 1024 := by exact_mod_cast small
    have d : (D:ℝ) = 2^106 := by exact_mod_cast (show D = 2^106 by decide +kernel)
    rw [d]; linarith
  apply nonpos_of_mul_nonpos_right _ dp
  rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← u_eq, u, E.real, E.real, E.real, sub_mulVec,
    smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  push_cast
  exact sub_nonpos.mpr (b.trans (mul_le_mul_of_nonneg_right m (dot_self_nonneg _)))

def difference {ι : Type} [DecidableEq ι] [Fintype ι] (e δ : ℝ) (A B U : Sq ι) :=
  let J := swap A B (swap A B 1)
  (δ - e^2) • (1 : Sq ι) - (4*(1+e)) • (Bᵀ*B) +
    (4:ℝ) • (Bᵀ*J*B) + (2*e) • J + U - (Aᵀ*U*A+Bᵀ*U*B)

def lhs (e δ : ℝ) :=
  (δ - e^2) • (1 : Sq (Fin n)) - (4*(1+e)) • ((p.B n)ᵀ * p.B n) +
    (4:ℝ) • ((p.B n)ᵀ * J q p n * p.B n) + (2*e) • J p q n + p.V n -
    ((p.A n)ᵀ * p.V n * p.A n + (p.B n)ᵀ * q.V n * p.B n)

theorem poly {a b z : ℤ} {e δ : ℝ} (ha : (a:ℝ) = e*b) (hz : (z:ℝ) = δ*D) :
    (p.residual q a b z).real n =
      ((b:ℝ)^2 * D^6) • lhs p q n e δ := by
  unfold residual
  simp only [E.real, j_eq, u_eq, left_eq, right_eq, lt_eq, rt_eq, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ha, hz, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, lhs, Matrix.mul_assoc]
  module

theorem calc_diff {ι : Type} [DecidableEq ι] [Fintype ι] (e δ : ℝ) (A B U : Sq ι) (x : ι → ℝ) :
    x ⬝ᵥ difference e δ A B U *ᵥ x =
      δ*(x ⬝ᵥ x) + x ⬝ᵥ U *ᵥ x -
      (charge e A B (swap A B 1) (swap A B (swap A B 1)) x +
       (A *ᵥ x) ⬝ᵥ U *ᵥ (A *ᵥ x) + (B *ᵥ x) ⬝ᵥ U *ᵥ (B *ᵥ x)) := by
  have hm : x ⬝ᵥ (Bᵀ*B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    simpa only [one_mulVec, Matrix.mul_one] using congruent B 1 B x x
  have hs : (swap A B 1)ᵀ = swap A B 1 := by
    simp only [swap, Matrix.mul_one, transpose_add, transpose_mul, transpose_transpose, add_comm]
  have hj : x ⬝ᵥ (swap A B (swap A B 1)) *ᵥ x =
      2*((A *ᵥ x) ⬝ᵥ (swap A B 1) *ᵥ (B *ᵥ x)) := by
    rw [swap, add_mulVec, dotProduct_add, congruent, congruent,
      symm_dot hs (B *ᵥ x) (A *ᵥ x), dotProduct_comm ((swap A B 1) *ᵥ (B *ᵥ x)), two_mul]
  simp only [difference, charge, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hm, hj, congruent]
  ring

def tri (X Y : Sq (Fin n)) : Sq (Fin n ⊕ Fin n) := fromBlocks X 0 0 Y
def even := tri n (p.A n) (q.A n)
def odd : Sq (Fin n ⊕ Fin n) := fromBlocks 0 (q.B n) (p.B n) 0
def potential := tri n (p.V n) (q.V n)

theorem double (X Y : Sq (Fin n)) (x : Fin n ⊕ Fin n → ℝ) :
    x ⬝ᵥ tri n X Y *ᵥ x =
    (x ∘ Sum.inl) ⬝ᵥ (X *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (Y *ᵥ (x ∘ Sum.inr)) := by
  simp [tri, fromBlocks_mulVec, dot_sum]

theorem both :
    1 - (even p q n)ᵀ * even p q n - (odd p q n)ᵀ * odd p q n =
    tri n (1 - (p.A n)ᵀ*p.A n - (p.B n)ᵀ*p.B n) (1 - (q.A n)ᵀ*q.A n - (q.B n)ᵀ*q.B n) := by
  rw [← fromBlocks_one]
  simp [even, odd, tri, fromBlocks_transpose, fromBlocks_multiply]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem two :
    swap (even p q n) (odd p q n) (swap (even p q n) (odd p q n) 1) =
    tri n (J p q n) (J q p n) := by
  simp [swap, even, odd, tri, J, T, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]

theorem combine (e δ : ℝ) :
    difference e δ (even p q n) (odd p q n) (potential p q n) =
    tri n (lhs p q n e δ) (lhs q p n e δ) := by
  simp only [difference, two]
  rw [← fromBlocks_one]
  simp [lhs, even, odd, tri, potential, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add,
    fromBlocks_smul]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

/-- Quadratic form tests on a single sector. -/
structure Checked (a b z : ℤ) : Prop where
  gram : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ ((1 - (p.A n)ᵀ*p.A n - (p.B n)ᵀ*p.B n) *ᵥ x)
  residual : ∀ x, 0 ≤ x ⬝ᵥ lhs p q n ((a:ℝ)/b) (z/(D : ℝ)) *ᵥ x

theorem check {kg kr : ℕ} {a b z : ℤ} (hb : (0:ℝ) < b)
    (hg : (kg:ℤ)+E.cost n (E.shifted n kg p.gram) 1 < 2^(256-1:ℕ))
    (gg : E.ok 256 n kg (E.shifted n kg p.gram) = true)
    (hr : (kr:ℤ)+E.cost n (E.shifted n kr (p.residual q a b z)) 1 < 2^(800-1:ℕ))
    (rr : E.ok 800 n kr (E.shifted n kr (p.residual q a b z)) = true) :
    Checked p q n a b z := by
  refine ⟨p.gram_ok n (E.positive _ _ _ _ (by decide) hg gg), fun x => ?_⟩
  have m := E.positive _ _ _ _ (by decide) hr rr x
  rw [p.poly q n (e := (a:ℝ)/b) (div_mul_cancel₀ _ hb.ne').symm (div_mul_cancel₀ _ dp.ne').symm, smul_mulVec,
    dotProduct_smul, smul_eq_mul] at m
  exact nonneg_of_mul_nonneg_right m (by have := dp; positivity)

/-- Combine the two checked sectors and pass to infinite volume. -/
theorem bound [NeZero n] {a b z : ℤ} {α : ℝ} (small : n ≤ 1024)
    (he : (0:ℝ) < (a:ℝ)/b) (ha : 0 < α) (hb : α < 1/2) (hr : 1-α = α*(1+(a:ℝ)/b))
    (c : Checked p q n a b z) (d : Checked q p n a b z) :
    KitaevLimit.densityE α ≤ α^2/2*((z:ℝ)/2^106) := by
  rw [← show (D : ℝ) = 2^106 by exact_mod_cast (show D = 2^106 by decide +kernel)]
  refine variational (e := (a:ℝ)/b) (A := even p q n) (B := odd p q n) (U := potential p q n)
    he ha hb hr ?_ ?_ ?_
  · intro x
    rw [both, double]
    exact add_nonneg (c.gram _) (d.gram _)
  · intro x
    rw [potential, double]
    exact add_nonpos (p.neg n small _) (q.neg n small _)
  · intro x
    apply sub_nonneg.mp
    rw [← calc_diff, combine, double]
    exact add_nonneg (c.residual _) (d.residual _)

end
end Theory.KitaevCut.Trial.Ink
