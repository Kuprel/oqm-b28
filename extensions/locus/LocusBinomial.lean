import ReturnOrder

/-!
# Bernstein weights at the normalized coefficient indices
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


def weight (L i : ℕ) (x : ℝ) : ℝ :=
  (L.choose i:ℝ)*x^i*(1-x)^(L-i)

def node (L i : ℕ) : ℝ := (i:ℝ)/L

def size (n : ℕ) : ℕ := 4*(n*n)

theorem weight_nonneg (hx : x ∈ Icc (0:ℝ) 1) (L i : ℕ) : 0 ≤ weight L i x := by
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  unfold weight
  positivity

theorem total (x : ℝ) (L : ℕ) : ∑ i ∈ Finset.range (L+1), weight L i x = 1 := by
  have h := add_pow x (1-x) L
  rw [show x+(1-x)=1 by ring,one_pow] at h
  rw [← h.symm]
  apply Finset.sum_congr rfl
  intro i hi
  unfold weight
  ring

theorem weight_le_one (hx : x ∈ Icc (0:ℝ) 1) (hi : i ≤ L) : weight L i x ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => weight L k x)
    (fun k _ => weight_nonneg hx L k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact h.trans_eq (total x L)

theorem node_mem (hi : i ≤ L) : node L i ∈ Icc (0:ℝ) 1 := by
  by_cases h : L = 0
  · simp [node,h]
  exact ⟨by unfold node; positivity,(div_le_one (by positivity : (0:ℝ)<L)).mpr
    (by exact_mod_cast hi)⟩

theorem size_real (n : ℕ) : (size n:ℝ) = 4*(n:ℝ)^2 := by
  simp [size,sq]

theorem size_pos (hn : 0 < n) : 0 < size n := by
  unfold size
  positivity

theorem range_card (n : ℕ) : (size n:ℝ) + 1 ≤ (5:ℝ)^n := by
  rw [size_real]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (5:ℝ),Nat.cast_succ]
    nlinarith [show 0 ≤ (n:ℝ) * ((n:ℝ)-1) by
      rcases n.eq_zero_or_pos with rfl|hn
      · norm_num
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.one_le_cast.mpr hn))]

end
end Theory.KitaevCut.Locus
