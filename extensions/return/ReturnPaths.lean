import ReturnPositive

/-!
# Two nonnegative path sums
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment Polynomial

def source (n : ℕ) : PV n := delta n *ᵥ origin n

def path (v : PV n) (m : ℕ) : Polynomial ℤ := v ⬝ᵥ (pencilMatrix n ^ m *ᵥ v)

def base (n : ℕ) : Polynomial ℤ := ((n:Polynomial ℤ)+1)*(3+Polynomial.X)^2

theorem positive_origin (i : Cube n) : Positive (origin n i) := by
  by_cases h : i = vac n
  · simpa only [origin,h,Pi.single_eq_same] using positive_one
  · intro j
    simp [origin,h]

theorem positive_direction (i : Cube n) : 0 ≤ (direction n *ᵥ blank n) i := by
  let z : Cube n → ℝ := Pi.single i (1:ℝ)
  have hz : ∀ j, 0 ≤ z j := by
    intro j
    by_cases h : j = i <;> simp [z,h]
  obtain ⟨_,h⟩ := has_site zero_lt_one n
  have he := start 1 n
  rw [one_smul] at he
  rw [← he,← dotProduct_single_one (arm 1 n *ᵥ blank n) i,← symm_dot h.dsym,blank,
    single_one_dotProduct,vacuum]
  exact mul_nonneg zero_le_one (add_nonneg (hz _) (singles_nonneg _ _ hz))

theorem positive_source (i : Cube n) : Positive (source n i) := by
  apply positive_affine
  · exact (action_bound (order_delta n) (degree_origin n) i).trans (by decide)
  · intro t _
    change 0 ≤ (evaluate t ∘ (delta n *ᵥ origin n)) i
    rw [eval_action,eval_delta,eval_origin]
    exact positive_direction i

theorem positive_action {v : PV n} (hv : ∀ i, Positive (v i)) (m : ℕ) :
    ∀ i, Positive ((pencilMatrix n ^ m *ᵥ v) i) := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec]
    intro i
    exact positive_dot (matrix_positive i) ih

theorem positive_path {v : PV n} (hv : ∀ i, Positive (v i)) (m : ℕ) :
    Positive (path v m) := positive_dot hv (positive_action hv m)

theorem positive_return (n m : ℕ) : Positive (returns n m) :=
  positive_dot (positive_action positive_origin m) (positive_action positive_origin m)

theorem positive_number {a : ℤ} (ha : 0 ≤ a) : Positive (C a) := by
  intro i
  rw [coeff_C]
  split <;> simp [ha]

theorem positive_base (n : ℕ) : Positive (base n) := by
  have ha : Positive ((n:Polynomial ℤ)+1) := by
    simpa using positive_number (a := (n:ℤ)+1) (by positivity)
  have hb : Positive ((3:Polynomial ℤ)+Polynomial.X) := by
    apply Positive.add _ positive_X
    simpa using positive_number (a := 3) (by norm_num)
  rw [base,pow_two]
  exact ha.mul (hb.mul hb)

theorem agrees {f g : Polynomial ℤ}
    (h : ∀ t : ℝ, 0 < t → evaluate t f = evaluate t g) : f = g := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Ioi_infinite (0:ℝ)).mono
  intro t ht
  change Polynomial.eval t _ = Polynomial.eval t _
  rw [eval_map,eval_map]
  exact h t ht

theorem eval_base (t : ℝ) (n : ℕ) : evaluate t (base n) = mass t n := by
  simp [base,eval_X,map_ofNat,mass]

theorem eval_path (t : ℝ) (v : PV n) (m : ℕ) :
    evaluate t (path v m) =
      (evaluate t ∘ v) ⬝ᵥ (kernel t n ^ m *ᵥ (evaluate t ∘ v)) := by
  simp only [path,RingHom.map_dotProduct,eval_action,map_pow,eval_matrix]

theorem even_path (n m : ℕ) : path (origin n) (2*m) = returns n m := by
  apply agrees
  intro t ht
  rw [eval_path,eval_origin,eval_returns,entry ht,blank,single_one_dotProduct,mulVec_single_one]
  rfl

end
end Theory.KitaevCut.Return
