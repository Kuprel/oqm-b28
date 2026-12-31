import CutReflection

/-!
# The two end moments of the signed ground state

The reflection preserves the one-dimensional ground eigenspace of the square.
The moment of the last parity therefore equals the moment of the first flip.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Reflection
open Matrix
noncomputable section

/-- The first bit on the input side becomes the final parity on the output. -/
def dual : ∀ n, Matrix (Cube n) (Cube n) ℝ
  | 0 => 1
  | n+1 => fromCols (extend n * dual n) (other n * dual n)

theorem exchange (n : ℕ) : L n * dual n = dual n * T n := by
  cases n with
  | zero => simp [L, T]
  | succ n =>
    have h : L (n+1) * fromCols (extend n * dual n) (other n * dual n) =
        fromCols (extend n * dual n) (other n * dual n) *
        (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
      rw [mul_fromCols, fromCols_mul_fromBlocks, other, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, L_sq]
      simp
    exact h

theorem commute (e : ℝ) : ∀ n, D e n * dual n = dual n * D e n
  | 0 => by simp [dual]
  | n+1 => by
    have h : D e (n+1) * fromCols (extend n * dual n) (other n * dual n) =
        fromCols (extend n * dual n) (other n * dual n) * P e 1 (D e n) (T n) := by
      rw [mul_fromCols, P, fromCols_mul_fromBlocks, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        charge_extend, charge_other]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, one_mul,
        Matrix.mul_assoc, commute e n, exchange]
      congr 1
      module
    exact h

theorem extend_norm : ∀ n, (extend n)ᵀ * extend n = (2:ℝ) • (1 : Matrix (Cube n) (Cube n) ℝ)
  | 0 => by
    let B : Matrix (Cube 0 ⊕ Cube 0) (Cube 0) ℝ := fromRows 1 1
    have h : Bᵀ * B = (2:ℝ) • (1 : Matrix (Cube 0) (Cube 0) ℝ) := by
      simp [B, transpose_fromRows, fromCols_mul_fromRows, two_smul]
    exact h
  | n+1 => by
    let B := fromBlocks (extend n) 0 0 (extend n)
    have h : Bᵀ * B = (2:ℝ) • (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
      simp only [B, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add, extend_norm n]
      rw [← fromBlocks_one, fromBlocks_smul]
      simp
    exact h

theorem extend_orthogonal : ∀ n, (extend n)ᵀ * other n = 0
  | 0 => by
    let B : Matrix (Cube 0 ⊕ Cube 0) (Cube 0) ℝ := fromRows 1 1
    have h : Bᵀ * (fromBlocks (L 0) 0 0 (-L 0) * B) = 0 := by
      simp [B, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
    exact h
  | n+1 => by
    rw [other_step]
    have h : (fromBlocks (extend n) 0 0 (extend n))ᵀ *
        fromBlocks (other n) 0 0 (-(other n)) = 0 := by
      simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_neg, extend_orthogonal n]
    exact h

theorem dual_norm : ∀ n, (dual n)ᵀ * dual n = (2:ℝ)^n • (1 : Matrix (Cube n) (Cube n) ℝ)
  | 0 => by simp [dual]
  | n+1 => by
    have e : (other n)ᵀ * extend n = 0 := by
      simpa using congrArg Matrix.transpose (extend_orthogonal n)
    have u : (other n)ᵀ * other n = (2:ℝ) • (1 : Matrix (Cube n) (Cube n) ℝ) := by
      rw [other, transpose_mul, L_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (L (n+1)),
        L_sq, Matrix.one_mul, extend_norm]
    let B := fromCols (extend n * dual n) (other n * dual n)
    have h : Bᵀ * B = (2:ℝ)^(n+1) • (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
      rw [← fromBlocks_one,fromBlocks_smul]
      simp only [B, transpose_fromCols, fromRows_mul_fromCols, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (extend n)ᵀ (extend n), ← Matrix.mul_assoc (other n)ᵀ (extend n),
        ← Matrix.mul_assoc (extend n)ᵀ (other n), ← Matrix.mul_assoc (other n)ᵀ (other n),
        u, extend_norm, extend_orthogonal, e, Matrix.zero_mul, Matrix.mul_zero, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, dual_norm n, smul_zero, smul_smul, pow_succ']
    exact h


theorem scaled (n : ℕ) (u v : Cube n → ℝ) :
    (dual n *ᵥ u) ⬝ᵥ (dual n *ᵥ v) = (2:ℝ)^n * (u ⬝ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dual_norm, smul_mulVec,
    one_mulVec, smul_dotProduct, smul_eq_mul]

variable {e s : ℝ} {n : ℕ} {u : Cube n → ℝ}

/-- Simplicity of the bottom eigenspace, applied to the transformed vector. -/
theorem reflected (he : 0 < e) (hu : Good (D e n) u s) :
    ∃ c : ℝ, dual n *ᵥ u = c • u ∧ c^2 = (2:ℝ)^n := by
  let v := dual n *ᵥ u
  have st := site he n
  have hp := hu.pos st.neg st.conn
  have ev : (D e n * D e n) *ᵥ v = s^2 • v := by
    have hv : D e n *ᵥ v = s • v := by
      unfold v
      rw [mulVec_mulVec, commute, ← mulVec_mulVec, hu.eig, mulVec_smul]
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, pow_two]
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun i => v i / u i) Finset.univ_nonempty
  let c := v x / u x
  have w : v = c • u := by
    apply sub_eq_zero.mp
    by_contra hne
    refine absurd (pos_of_nonneg st.neg st.conn (E := s^2) (fun y => ?_) hne ?_ x) ?_
    · exact sub_nonneg.mpr ((le_div_iff₀ (hp y)).mp (hx y (Finset.mem_univ _)))
    · rw [mulVec_sub, ev, mulVec_smul, hu.sq, smul_sub, smul_comm]
    · change ¬ 0 < v x - c * u x
      rw [show c * u x = v x from div_mul_cancel₀ _ (hp x).ne', sub_self]
      exact lt_irrefl _
  refine ⟨c, w, ?_⟩
  have h : v ⬝ᵥ v = (2:ℝ)^n * (u ⬝ᵥ u) := scaled n u u
  rw [w, dotProduct_smul, smul_dotProduct, hu.unit, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  rwa [pow_two]

theorem moments (he : 0 < e) (hu : Good (D e n) u s) :
    u ⬝ᵥ (L n *ᵥ u) = u ⬝ᵥ (T n *ᵥ u) := by
  obtain ⟨c,hc,hq⟩ := reflected he hu
  have h := scaled n u (T n *ᵥ u)
  rw [mulVec_mulVec, ← exchange, ← mulVec_mulVec, hc, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, hq] at h
  exact mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0) h

theorem flip_pos (he : 0 < e) (hu : Good (D e n) u s) :
    0 < u ⬝ᵥ (T n *ᵥ u) := by
  have st := site he n
  have hp := hu.pos st.neg st.conn
  have h0 (i : Cube n) : 0 ≤ (T n *ᵥ u) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (st.tpos i j) (hu.nonneg j)
  have hn : T n *ᵥ u ≠ 0 := by
    intro h
    have hw := congrArg (T n *ᵥ ·) h
    rw [mulVec_mulVec, st.tsq, one_mulVec, mulVec_zero] at hw
    exact hu.ne hw
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hu.nonneg j) (h0 j))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) ((h0 i).lt_of_ne hi.symm)⟩

end
end Theory.KitaevCut.Reflection

