import ReturnStrict

/-!
# The normalized kernel with one singleton as the reference state
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

abbrev Vec (n : ℕ) := Config n → ℝ

def step (α : ℝ) {n : ℕ} (v : Vec n) : Vec n :=
  (Survival.factor (parameter α) n)⁻¹ • (kernel (parameter α) n *ᵥ v)

theorem step_add (α : ℝ) (v w : Vec n) :
    step α (v+w) = step α v + step α w := by rw [step,step,step,mulVec_add,smul_add]

theorem step_smul (α t : ℝ) (v : Vec n) :
    step α (t • v) = t • step α v := by rw [step,step,mulVec_smul,smul_comm]

theorem step_order (ha : α ∈ Ioo (0:ℝ) (1/2)) {v w : Vec n} (h : v ≤ w) :
    step α v ≤ step α w := by
  intro u
  have hs := (parameter_pos ha).le
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (factor_pos hs n).le)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (kernel_nonneg hs n u j)

theorem step_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) {v : Vec n} (h : 0 ≤ v) : 0 ≤ step α v := by
  simpa only [step,mulVec_zero,smul_zero] using step_order ha h

theorem step_eigen (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Vec n, (∀ x, 0 < u x) ∧ step α u = root α n • u := by
  obtain ⟨u,hu,h⟩ := eigen ha n
  refine ⟨u,hu,?_⟩
  rw [step,h,smul_smul,inv_mul_cancel_left₀ (factor_pos (parameter_pos ha).le n).ne']

theorem single_point (i : Fin (n+3)) : singles n (point i) = 1 := by
  simp [singles,(point_injective n).eq_iff]

theorem singles_nonneg (n : ℕ) : (0 : Vec n) ≤ singles n :=
  fun _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

def mask (v : Vec n) : Vec n := fun x => if singles n x = 1 then 0 else v x

theorem single_cases (x : Config n) :
    (∃ i : Fin (n+3), point i = x) ∨ singles n x = 0 := by
  by_cases h : ∃ i, point i = x
  · exact Or.inl h
  push Not at h
  exact Or.inr (by simp [singles,h])

theorem mask_order {v w : Vec n} (h : v ≤ w) : mask v ≤ mask w := by
  intro x
  simp only [mask]
  split
  · exact le_rfl
  exact h x

theorem mask_point (v : Vec n) (i : Fin (n+3)) : mask v (point i) = 0 := by
  simp [mask,single_point]

theorem mask_nn {v : Vec n} (h : 0 ≤ v) : 0 ≤ mask v := by
  intro x
  simp only [mask,Pi.zero_apply]
  split
  · exact le_rfl
  exact h x

end
end Theory.KitaevPauli.Ring.Hit
