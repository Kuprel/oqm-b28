import WalshPrice

/-!
# A bound for the change of the mixed energy on the scale of the overlap
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def square (t : ℝ) (u : Vec n) := (D t n * D t n) *ᵥ u

def cost (t : ℝ) (u : Vec n) : Vec n := fun x => LogRatio.price t n x * u x

def neighbors (u : Vec n) := ∑ i ∈ range n, (u ∘ LogRatio.edge n i)

theorem square_delta (ht : 0 < t) (hr : 0 < r) (y : Vec n) :
    square r y - square t y =
      (2:ℝ) • (cost r y - cost t y - (r-t) • neighbors y) := by
  funext x
  simp only [square,cost,neighbors,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Function.comp_apply,LogRatio.square_row ht,LogRatio.square_row hr]
  linarith only [outgoing_diff r t y x]

variable {u y : Vec n}

theorem cost_mixed (ht : 0 < t) (htr : t < r) (hr : r ≤ 1)
    (hu : Good (D t n) u s) (hy : ∀ i, 0 ≤ y i) :
    |(cost r y - cost t y) ⬝ᵥ u| ≤ 3*(r-t)*(n+1:ℝ)*(y ⬝ᵥ u) := by
  unfold dotProduct
  rw [mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  simp only [Pi.sub_apply,cost,← sub_mul,abs_mul,abs_of_nonneg (hy i),
    abs_of_nonneg (hu.nonneg i)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_diff ht htr hr i) (mul_nonneg (hy i) (hu.nonneg i))

theorem neighbors_bound (ht : 0 < t) (hu : Good (D t n) u s)
    (hy : Below y y) : neighbors y ⬝ᵥ u ≤ n*(y ⬝ᵥ u) := by
  rw [neighbors,sum_dotProduct]
  calc
    _ ≤ ∑ _i ∈ range n, y ⬝ᵥ u := by
      refine sum_le_sum fun i _ => ?_
      have h : y ∘ LogRatio.edge n i =
          (y ∘ FarSign.flip n i) ∘ FarSign.flip n (i+1) := by
        funext j; simp only [Function.comp_apply,edge_flip]
      rw [h]
      exact ((hy.shift i).shift (i+1)).main ht hu
    _ = _ := by simp

theorem square_bound (ht : 0 < t) (htr : t < r) (hr : r ≤ 1)
    (hu : Good (D t n) u s) (hy : ∀ i, 0 ≤ y i) (hf : Below y y) :
    |(square r y - square t y) ⬝ᵥ u| ≤ 8*(r-t)*(n+1:ℝ)*(y ⬝ᵥ u) := by
  have pos : 0 ≤ y ⬝ᵥ u := sum_nonneg fun i _ => mul_nonneg (hy i) (hu.nonneg i)
  have ok : 0 ≤ neighbors y ⬝ᵥ u := by
    rw [neighbors,sum_dotProduct]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hy _) (hu.nonneg _)
  rw [square_delta ht (ht.trans htr),smul_dotProduct,smul_eq_mul,sub_dotProduct,
    smul_dotProduct,smul_eq_mul]
  obtain ⟨h,g⟩ := abs_le.mp (cost_mixed ht htr hr hu hy)
  have hd := sub_nonneg.mpr htr.le
  have h1 := mul_le_mul_of_nonneg_left (neighbors_bound ht hu hf) hd
  have h2 := mul_nonneg hd ok
  have h3 := mul_nonneg hd pos
  have h4 := mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)
  apply abs_le.mpr
  constructor <;> linarith only [h,g,h1,h2,h3,h4]

end
end Theory.KitaevCut.Walsh
