import AxesLayers

/-!
# Checking the coefficients of cross products
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Axes
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

variable {σ : Type} [Fintype σ]
  {S : Finset (σ → ℕ)} {A B : (σ → ℕ) → ℝ}
  {ω : σ → ℕ} {X : σ → ℝ}

/-- Collect the coefficient indexed by `w` in the difference
`B_r A_s - A_r B_s`. The weights and the evaluation point do not enter. -/
def compareAt [DecidableEq σ] (S : Finset (σ → ℕ)) (ω : σ → ℕ)
    (A B : (σ → ℕ) → ℝ) (r s : ℕ) (w : σ → ℕ) : ℝ :=
  ∑ p ∈ layer S ω r ×ˢ layer S ω s with p.1 + p.2 = w,
    (B p.1 * A p.2 - A p.1 * B p.2)

theorem value_product (R T : Finset (σ → ℕ)) (A B : (σ → ℕ) → ℝ) (X : σ → ℝ) :
    value R A X * value T B X =
    ∑ p ∈ R ×ˢ T, A p.1 * B p.2 * monomial X (p.1+p.2) := by
  unfold value
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [monomial_add]
  ring

theorem compare_sum [DecidableEq σ] (S : Finset (σ → ℕ)) (ω : σ → ℕ)
    (A B : (σ → ℕ) → ℝ) (X : σ → ℝ) (r s : ℕ) :
    piece S ω B X r * piece S ω A X s - piece S ω A X r * piece S ω B X s =
      ∑ w ∈ (layer S ω r ×ˢ layer S ω s).image (fun p => p.1+p.2),
        compareAt S ω A B r s w * monomial X w := by
  let T := layer S ω r ×ˢ layer S ω s
  let g : (σ → ℕ) × (σ → ℕ) → (σ → ℕ) := fun p => p.1+p.2
  let f : (σ → ℕ) × (σ → ℕ) → ℝ := fun p =>
    B p.1 * A p.2 * monomial X (g p) - A p.1 * B p.2 * monomial X (g p)
  have e := sum_fiberwise_of_maps_to (s := T) (t := T.image g) (g := g)
    (fun p hp => mem_image_of_mem g hp) f
  unfold piece
  rw [value_product,value_product,← sum_sub_distrib]
  change ∑ p ∈ T, f p = _
  rw [← e]
  refine sum_congr rfl fun w _ => ?_
  unfold compareAt
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have hw : g p = w := (mem_filter.mp hp).2
  unfold f
  rw [hw,sub_mul]

theorem pair_product [DecidableEq σ] (hX : ∀ i, 0 < X i)
    (h : ∀ w, 0 ≤ compareAt S ω A B r s w) :
    piece S ω A X r * piece S ω B X s ≤ piece S ω A X s * piece S ω B X r := by
  rw [mul_comm (piece S ω A X s),← sub_nonneg,compare_sum]
  exact sum_nonneg fun w _ => mul_nonneg (h w) (monomial_pos hX w).le

end
end Theory.KitaevCut.Axes
