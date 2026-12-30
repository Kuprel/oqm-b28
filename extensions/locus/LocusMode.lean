import LocusBinomial

/-!
# The largest Bernstein basis value at a grid point
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem adjacent (hj : j < L) (x : ℝ) :
    weight L (j+1) x * (((j:ℝ)+1)*(1-x)) =
      weight L j x * (((L:ℝ)-j)*x) := by
  have h : (L.choose (j+1):ℝ)*((j:ℝ)+1) = (L.choose j:ℝ)*((L:ℝ)-j) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq L j)
    push_cast [Nat.cast_sub hj.le] at hc
    exact hc
  unfold weight
  rw [pow_succ x,show L-j=L-(j+1)+1 by omega,pow_succ (1-x)]
  linear_combination x^j * x * (1-x)^(L-(j+1)) * (1-x) * h

theorem node_eq (hL : 0 < L) (i : ℕ) : (L:ℝ)*node L i = i := by
  unfold node
  field_simp

theorem at_mode (hi : i < L) (hj : j ≤ L) :
    weight L j (node L i) ≤ weight L i (node L i) := by
  have hL : 0 < L := by omega
  have he := node_eq hL i
  have hx := node_mem hi.le
  have ht : node L i < 1 :=
    (div_lt_one (by positivity : (0:ℝ)<L)).mpr (by exact_mod_cast hi)
  rcases le_total j i with h|hr
  · clear hj
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (show 0 < ((k:ℝ)+1)*(1-node L i) by
        have := sub_pos.mpr ht
        positivity)
      rw [adjacent (by omega)]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hx L _)
      have hu : (k:ℝ)+1 ≤ i := by exact_mod_cast hk
      nlinarith only [hu,he,hx.1]
  · induction j, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((k:ℝ)+1)*(1-node L i) by
        have := sub_pos.mpr ht
        positivity)
      rw [adjacent (by omega)]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hx L _)
      have hu : (i:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [hu,he,hx.2]

theorem mode_lower (hi : i < L) :
    1 ≤ ((L:ℝ)+1)*weight L i (node L i) := by
  have h := Finset.sum_le_card_nsmul (Finset.range (L+1))
    (fun j => weight L j (node L i)) (weight L i (node L i))
    (fun j hj => at_mode hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [total,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  exact h

end
end Theory.KitaevCut.Locus
