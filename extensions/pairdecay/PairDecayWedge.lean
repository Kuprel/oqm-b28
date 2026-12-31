import PairDecayLoss

/-!
# Cancellation when both copies reach the same state
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {U V : Matrix ι ι ℂ} {u : ι → ℝ} {x y : ι → ℂ}
    {A B R M L δ f g : ℝ} {l : ℕ} {o : ι}

def cross (x y : ι → ℂ) (i j : ι) := x i * y j - y i * x j

def Area (u : ι → ℝ) (A : ℝ) (x y : ι → ℂ) :=
  ∀ i j, ‖cross x y i j‖ ≤ A * u i * u j

omit [Fintype ι] [DecidableEq ι] in
theorem area_pair (hx : Dom u A x) (hy : Dom u B y) :
    Area u (2*A*B) x y := by
  intro i j
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  have h1 := mul_le_mul (hx i) (hy j) (norm_nonneg _) ((norm_nonneg _).trans (hx i))
  have h2 := mul_le_mul (hy i) (hx j) (norm_nonneg _) ((norm_nonneg _).trans (hy i))
  linarith only [h1,h2]

omit [Fintype ι] [DecidableEq ι] in
theorem area_add {w : ι → ℂ} (hy : Area u A x y) (hw : Area u B x w) :
    Area u (A+B) x (y+w) := by
  intro i j
  rw [show cross x (y+w) i j = cross x y i j + cross x w i j by
    simp only [cross,Pi.add_apply]; ring,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hy i j) (hw i j))

omit [Fintype ι] [DecidableEq ι] in
theorem area_mono (hu : ∀ i, 0 < u i) (hx : Area u A x y) (h : A ≤ B) : Area u B x y :=
  fun i j => (hx i j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (hu i).le) (hu j).le)

omit [DecidableEq ι] in
theorem area_row (h : Controls P U) (hp : P *ᵥ u = u) (ha : Area u A x y) (i : ι) :
    Dom u (A * u i) (fun j => (U *ᵥ fun m => cross x y m j) i) := by
  intro j
  have hj : Dom u (A * u j) (fun m => cross x y m j) :=
    fun m => (ha m j).trans_eq (by ring)
  exact (stable h hp hj i).trans_eq (by ring)

omit [DecidableEq ι] in
theorem wedge_identity (U : Matrix ι ι ℂ) (x y : ι → ℂ) (i j : ι) :
    cross (U *ᵥ x) (U *ᵥ y) i j =
      (U *ᵥ fun v => (U *ᵥ fun w => cross x y w v) i) j := by
  simp only [cross,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,
    mul_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq ι] in
theorem area_step (h : Controls P U) (hp : P *ᵥ u = u) (ha : Area u A x y) :
    Area u A (U *ᵥ x) (U *ᵥ y) := by
  intro i j
  rw [wedge_identity]
  exact stable h hp (area_row h hp ha i) j

theorem area_contract (h : Controls P U) (hp : P *ᵥ u = u) (ha : Area u A x y)
    (hA : 0 ≤ A) (hu : ∀ i, 0 < u i) (hM : 0 ≤ M)
    (hm : ∀ i, M * u i ≤ P i o * u o) :
    Area u (A * (1-M^2)) (U *ᵥ x) (U *ᵥ y) := by
  intro i j
  rw [wedge_identity]
  have ho : Dom u (A * u o) (fun m => cross x y m o) :=
    fun m => (ha m o).trans_eq (by ring)
  have h0 : ‖cross x y o o‖ + A*u o*u o ≤ A*u o*u o := by simp [cross,mul_comm]
  have hi := row_loss h hp ho h0 i
  have h1 := row_loss h hp (area_row h hp ha i)
    (M:=P i o * (A*u o*u o)) (o:=o) (by linarith only [hi]) j
  have hh := mul_le_mul (hm i) (hm j) (mul_nonneg hM (hu j).le)
    (mul_nonneg (nonneg h i o) (hu o).le)
  linarith only [h1,mul_le_mul_of_nonneg_left hh hA]

end
end Theory.KitaevCut.PairDecay
