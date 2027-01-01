import ArmPairTest

/-! Entrywise matrix certificates using the charge and its shifted square. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

def gap (t K : ℝ) (n : ℕ) : Mat n := arm t n * arm t n - K • (1 : Mat n)

theorem gap_action (t K : ℝ) (z : V n) (i : Cube n) :
    (gap t K n *ᵥ z) i = (arm t n *ᵥ (arm t n *ᵥ z)) i - K*z i := by
  rw [gap,sub_mulVec,← mulVec_mulVec,smul_mulVec,one_mulVec]
  rfl

variable {m : ℕ}

structure Probe (m n : ℕ) where
  base : Matrix (Fin m) (Cube n) ℝ
  step : Matrix (Fin m) (Cube n) ℝ
  sq : Matrix (Fin m) (Cube n) ℝ
  base_nn : ∀ i j, 0 ≤ base i j
  step_nn : ∀ i j, 0 ≤ step i j
  sq_nn : ∀ i j, 0 ≤ sq i j

def rows (X : Probe m n) (t K : ℝ) :=
  X.base + X.step * arm t n + X.sq * gap t K n

theorem input_nn {ι : Type} {A : Matrix ι (Cube n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hu : ∀ i, 0 ≤ u i) (i : ι) : 0 ≤ (A *ᵥ u) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hu j)

theorem probe_nn (X : Probe m n) (hu : cone t K u) (i : Fin m) :
    0 ≤ (rows X t K *ᵥ u) i := by
  rw [rows,add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,Pi.add_apply,Pi.add_apply]
  refine add_nonneg (add_nonneg (input_nn X.base_nn (fun j => (hu.1 j).le) i)
    (input_nn X.step_nn hu.2.1 i)) (input_nn X.sq_nn ?_ i)
  intro j
  rw [gap_action]
  exact sub_nonneg.mpr (hu.2.2 j).le

def witness (t K B : ℝ) (X Y : Probe m n) : Prop :=
  ∀ i j, ((rows X t K)ᵀ * rows Y t K) i j ≤ (direction n + B • arm t n) i j

theorem checked {B : ℝ} {X Y : Probe m n} (h : witness t K B X Y)
    (hu : cone t K u) (hv : cone t K v) :
    -B*(u ⬝ᵥ (arm t n *ᵥ v)) ≤ mix u v := by
  have h1 : 0 ≤ u ⬝ᵥ (((rows X t K)ᵀ * rows Y t K) *ᵥ v) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (probe_nn X hu i) (probe_nn Y hv i)
  have h2 : 0 ≤ u ⬝ᵥ ((direction n + B • arm t n - (rows X t K)ᵀ * rows Y t K) *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu.1 i).le
      (input_nn (fun i j => sub_nonneg.mpr (h i j)) (fun j => (hv.1 j).le) i)
  rw [sub_mulVec,add_mulVec,smul_mulVec,dotProduct_sub,dotProduct_add,dotProduct_smul,
    smul_eq_mul] at h2
  unfold mix
  linarith only [h1,h2]

theorem single_of_witness
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (K B : ℝ) (hb : 0 ≤ B)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∃ m, ∃ X Y : Probe m n, witness t K B X Y) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single hp K B hb
  refine hc.mono fun n hn t ht u v hu hv => ?_
  obtain ⟨m,X,Y,h⟩ := hn t ht
  exact checked h hu hv

end
end Theory.KitaevCut.ArmPair
