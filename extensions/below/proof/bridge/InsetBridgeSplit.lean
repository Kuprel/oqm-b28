import InsetEndFinite

/-!
# Splitting the two-ended estimate into two products

The even part of a left matrix can be paired with the right metric
alone. We use separate storage inequalities for that part and for the
remaining product. This permits the two large state spaces to be
tested separately at the boundary.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Bridge
open Matrix Galerkin
noncomputable section

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable {a : Side I L} {b : Side J R} {X : Word → Matrix I J ℝ}
variable {A T D W E : Matrix I I ℝ} {H P C V U : Matrix J J ℝ} {n : ℕ}

def DiagonalBlock (σ : I → ℝ) (A : Matrix I I ℝ) : Prop :=
  ∀ i k, A i k ≠ 0 → σ i = σ k

theorem cancel {σ : I → ℝ} {τ : J → ℝ} {x : Matrix I J ℝ} {s : ℝ}
    (hx : Sector σ τ s x) (hs : s ≠ 0)
    (hl : DiagonalBlock σ A) (hr : OffBlock τ H) : box A H x = 0 := by
  simp only [box, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : τ j = τ i
  · simp only [hr _ _ hij]; ring
  suffices hh : (∑ k, (∑ l, x l i * A l k) * x k j) = 0 by simp only [hh]; ring
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : x k j = 0
  · simp only [hk]; ring
  suffices hh : (∑ l, x l i * A l k) = 0 by simp only [hh]; ring
  apply Finset.sum_eq_zero
  intro l _
  by_cases hli : x l i = 0
  · simp only [hli]; ring
  by_cases hlk : A l k = 0
  · simp only [hlk]; ring
  have h := hx k j hk
  have h' := hx l i hli
  rw [hl l k hlk] at h'
  have hne : σ k ≠ 0 := fun hz => hs (by simp only [← h, hz]; ring)
  exact (hij (mul_left_cancel₀ hne (h.trans h'.symm))).elim

theorem drop_odd {j : ℕ} {u : Series} (ha : Sound a true) (hb : Sound b false)
    (hu : Pure 1 u) (hA : DiagonalBlock a.tag A) (hO : OffBlock b.tag (H-P)) (r : ℝ) :
    cost a b j r u A H = cost a b j r u A P := by
  apply sub_eq_zero.mp
  rw [← diff_cost]
  have hv : value (states a b (depth j) (coord r u)) A (H-P) = 0 := by
    funext w
    have h := sector ha.grade hb.grade (hu.weight r) (depth j) w
    have hs : (1 : ℝ) * sign w ≠ 0 := by
      rw [one_mul]
      intro hh
      have hsq := sign_square w
      simp [hh] at hsq
    exact cancel h hs hA hO
  rw [cost,hv,node_sum]
  simp

theorem restore_pair
    (hA : (test a.ports A D).PosSemidef) (hT : (test a.ports T W).PosSemidef)
    (hP : (test b.ports P V).PosSemidef) (hH : (test b.ports H C).PosSemidef)
    (hd : D.PosSemidef) (hw : W.PosSemidef) (hu : U.PosSemidef)
    (hx : shortState n X) (hl : ∀ w, ∃ Y, Link a.ports b.ports X w Y)
    {δ γ m q : ℝ} (hd0 : 0 ≤ δ) (hg : 0 ≤ γ)
    (hmetric : m ≤ nodes n (value X E (H + δ • U)))
    (hc : nodes n (value X A H) = nodes n (value X A P))
    (hend : 0 ≤ remainder D A V P (X []) (X [false]) (X [true]) +
      remainder W T C H (X []) (X [false]) (X [true]) + q) :
    γ * m ≤ nodes n (value X (A + T + γ • E) (H + δ • U)) + q := by
  have hv : value X (A + T + γ • E) (H + δ • U) =
      value X A H + value X T H + δ • (value X A U + value X T U) +
      γ • value X E (H + δ • U) := by
    funext w
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,box_add_left,
      box_scalar_left,box_add_right,box_scalar_right]
    ring
  rw [hv,nodes_add,nodes_add,nodes_add,nodes_smul,nodes_add,nodes_smul,hc]
  have h₀ := splice hA hP hx hl
  have h₁ := splice hT hH hx hl
  have h₂ := mul_nonneg hd0 (add_nonneg (left b.ports hA hd hu hx hl)
      (left b.ports hT hw hu hx hl))
  have h₃ := mul_le_mul_of_nonneg_left hmetric hg
  linarith only [h₀,h₁,h₂,h₃,hend]

end
end Theory.KitaevCut.Inset.Ends.Bridge
