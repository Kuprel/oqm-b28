import Kitaev.Cut.Noise

/-! Complete the square with a skew matrix on the last bits of the prefix. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Field
open Finset Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℝ} {D T J : Matrix ι ι ℝ}

def jump (s : ℕ → ℝ) (K : Mat) : Mat := fun u w => (s u - s w) * K u w
def extra (D T : Matrix ι ι ℝ) (s : ℝ) := D + (1-s) • T
def Skew (p : ℕ) (K : Mat) := ∀ u < p, ∀ w < p, K u w = -K w u

theorem skew_gen (h : Site e D T J) {p : ℕ} {K : Mat} (sk : Skew p K)
    (s : ℕ → ℝ) (v : ℕ → ι → ℝ) :
    0 ≤ ∑ u ∈ range p, q (extra D T (s u)) (v u) -
      ∑ u ∈ range p, ∑ w ∈ range p, jump s K u w * (v u ⬝ᵥ (T *ᵥ v w)) +
      ∑ u ∈ range p, (∑ w ∈ range p, K u w • v w) ⬝ᵥ (∑ w ∈ range p, K u w • v w) := by
  let F := fun u => extra D T (s u) *ᵥ v u
  let V := fun u => ∑ w ∈ range p, K u w • v w
  have t : ∀ u, (F u + V u) ⬝ᵥ (F u + V u) = q (extra D T (s u)) (v u) +
      2 * ∑ w ∈ range p, K u w * (F u ⬝ᵥ v w) + V u ⬝ᵥ V u := by
    intro u
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (V u) (F u)]
    have b : F u ⬝ᵥ V u = ∑ w ∈ range p, K u w * (F u ⬝ᵥ v w) := dot_sum_right _ _ _ _
    rw [b, show q (extra D T (s u)) (v u) = F u ⬝ᵥ F u by rfl]
    ring
  have eq : 2 * ∑ u ∈ range p, ∑ w ∈ range p, K u w * (F u ⬝ᵥ v w) =
      -(∑ u ∈ range p, ∑ w ∈ range p, jump s K u w * (v u ⬝ᵥ (T *ᵥ v w))) := by
    have swap : ∑ u ∈ range p, ∑ w ∈ range p, K u w * (F u ⬝ᵥ v w) =
        ∑ u ∈ range p, ∑ w ∈ range p, -K u w * (v u ⬝ᵥ F w) := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
      rw [sk w (mem_range.1 hw) u (mem_range.1 hu), dotProduct_comm]
    rw [two_mul]
    nth_rewrite 2 [swap]
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    simp only [F, extra, jump, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [← symm_dot h.dsym, ← symm_dot h.tsym]
    ring
  have r : 0 ≤ ∑ u ∈ range p, (F u + V u) ⬝ᵥ (F u + V u) :=
    sum_nonneg fun _ _ => dot_self_nonneg _
  simp only [t, sum_add_distrib, ← mul_sum] at r
  rw [eq, ← sub_eq_add_neg] at r
  exact r

theorem split_q (e : ℝ) (D T : Matrix ι ι ℝ) (v : ι ⊕ ι → ℝ) :
    q (P e 0 D T) v = q (extra D T 1) (v ∘ Sum.inl) + q (extra D T (-1)) (v ∘ Sum.inr) := by
  rw [q, P, fromBlocks_mulVec, dot_sum]
  simp only [q, extra, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mul, zero_smul, sub_self,
    zero_mulVec, zero_add, add_zero, neg_mulVec, smul_mulVec,
    show (1:ℝ) - -1 = 2 by norm_num, add_mulVec, sub_eq_add_neg, ← neg_add, neg_dotProduct, dotProduct_neg, neg_neg]

end
end Theory.KitaevCut.Window.Field
