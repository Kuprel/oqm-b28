import MomentPair
import CutWalsh

/-!
# Vacuum overlap for a cut with one pin

The Walsh transform of the positive ground vector at the other end
provides a unit eigenvector with an explicit vacuum coordinate bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

theorem flat_row (n : ℕ) (i : Cube n) :
    (2:ℝ)^n * (walsh n (vac n) i)^2 = 1 := by
  induction n with
  | zero =>
    rw [walsh_zero, show i = vac 0 from Subsingleton.elim (α := Unit) _ _]
    simp
  | succ n ih =>
    obtain ⟨⟨x,j,y⟩,rfl⟩ := (pack n 0).surjective i
    rw [walsh_succ,merged,submatrix_apply,vac_cast (show n+1+0 = 0+1+n by omega),reflect,submatrix_apply,id_eq,
      Equiv.symm_apply_apply]
    have a : rev 0 n (vac (0+1+n)) = (vac 0,false,vac n) := by
      rw [← pack_zero]
      simp [rev]
    rw [a]
    change (2:ℝ)^(n+1) * ((1 : Mat 0) (vac 0) x * (had false j * walsh n (vac n) y))^2 = 1
    have h : (had false j)^2 = 1/2 := by
      cases j <;> norm_num [had,X,Z,div_pow]
    rw [show x = vac 0 from Subsingleton.elim (α := Unit) _ _, Matrix.one_apply_eq,
      one_mul,mul_pow,h,pow_succ]
    linarith only [ih y]

theorem squared_mass {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, (f i)^2 ≤ (∑ i, f i)^2 := by
  simp only [pow_two, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (s := Finset.univ)
      (f := f) (fun j _ => hf j) hi) (hf i)

theorem vacuum_lower {v : Cube n → ℝ} (hv : ∀ i, 0 < v i) (h : v ⬝ᵥ v = 1) :
    1 ≤ (2:ℝ)^n * ((walsh n *ᵥ v) (vac n))^2 := by
  let f := fun i => walsh n (vac n) i * v i
  have hf : ∀ i, 0 ≤ f i := fun i =>
    mul_nonneg ((walsh_sweep n).row i).le (hv i).le
  calc
    1 = ∑ i, (2:ℝ)^n * (f i)^2 := by
      simp only [f, mul_pow, ← mul_assoc, flat_row, one_mul]
      simpa only [dotProduct, pow_two] using h.symm
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (squared_mass f hf) (by positivity)

theorem seed (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (arm t n) u s) :
    ∃ w : Cube n → ℝ, w ⬝ᵥ w = 1 ∧ arm t n *ᵥ w = s • w ∧
      1 ≤ (2:ℝ)^n * (w (vac n))^2 := by
  obtain ⟨v,hv,hp⟩ := twin ht hu
  have hh := (walsh_sweep n).dual t ht
  have h : walsh n * other t n = arm t n * walsh n := by
    rw [arm,other,mul_add,hh.charge,hh.left,add_mul]
  refine ⟨walsh n *ᵥ v,?_,?_,vacuum_lower hp hv.unit⟩
  · rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,mul_eq_one_comm.mp hh.iso,
      one_mulVec,hv.unit]
  · rw [mulVec_mulVec,← h,← mulVec_mulVec,hv.eig,mulVec_smul]

end
end Theory.KitaevCut.Walk
