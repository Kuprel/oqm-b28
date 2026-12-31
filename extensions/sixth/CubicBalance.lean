import CubicEdge

/-!
# Testing a symmetric form against the square of a relative amplitude
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A : Mat n} {v f : Cube n → ℝ}

def entry (M : Mat n) (a b : Cube n → ℝ) (i j : Cube n) :=
  a i * (M i j * b j) + a j * (M j i * b i)

def layer (v f : Cube n → ℝ) (m : ℕ) (i : Cube n) := v i * f i ^ m

def half (v f : Cube n → ℝ) (i : Cube n) := v i * Real.sqrt (f i) ^ 3

theorem sum_entry (A : Mat n) (v f : Cube n → ℝ) :
    ∑ i, ∑ j, entry A v f i j = 2*(v ⬝ᵥ (A *ᵥ f)) := by
  unfold entry
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => v j * (A j i * f i)),two_mul]
  simp only [dotProduct,mulVec,Finset.mul_sum]

theorem symmetric_value (h : Aᵀ = A) (i j : Cube n) : A j i = A i j := by
  exact congrArg (fun Q : Mat n => Q i j) h

theorem entry_le (hs : Aᵀ = A) (hn : Neg A) (hv : 0 ≤ v) (hf : 0 ≤ f)
    (i j : Cube n) :
    entry A (layer v f 3) v i j ≤ entry A (layer v f 2) (layer v f 1) i j := by
  unfold entry layer
  rw [symmetric_value hs i j]
  by_cases h : i = j
  · subst j
    exact le_of_eq (by ring)
  have p := mul_nonpos_of_nonpos_of_nonneg (hn i j h)
    (mul_nonneg (mul_nonneg (hv i) (hv j)) (monotone (hf i) (hf j)))
  linarith only [p]

theorem balance (hs : Aᵀ = A) (hn : Neg A) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    layer v f 3 ⬝ᵥ (A *ᵥ v) ≤ layer v f 2 ⬝ᵥ (A *ᵥ layer v f 1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => entry_le hs hn hv hf i j
  rw [sum_entry,sum_entry] at h
  linarith only [h]

theorem half_sq (hv : 0 ≤ f) (v : Cube n → ℝ) :
    half v f ⬝ᵥ half v f = layer v f 3 ⬝ᵥ v := by
  apply Finset.sum_congr rfl
  intro i _
  unfold half layer
  rw [show v i * Real.sqrt (f i) ^ 3 * (v i * Real.sqrt (f i) ^ 3) =
    v i * (Real.sqrt (f i) ^ 2)^3 * v i by ring,Real.sq_sqrt (hv i)]

end
end Theory.KitaevCut.Cubic
