import AxesOrder

/-!
# Coefficients grouped by the degree of a rescaling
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

/-- Substitute positive field variables in a single monomial. -/
def monomial (X : σ → ℝ) (u : σ → ℕ) : ℝ := ∏ i, X i ^ u i

def value (S : Finset (σ → ℕ)) (A : (σ → ℕ) → ℝ) (X : σ → ℝ) : ℝ :=
  ∑ u ∈ S, A u * monomial X u

def scale (ω : σ → ℕ) (z : ℝ) (X : σ → ℝ) (i : σ) : ℝ :=
  X i * z ^ ω i

def degree (ω u : σ → ℕ) : ℕ := ∑ i, ω i * u i

def layer (S : Finset (σ → ℕ)) (ω : σ → ℕ) (r : ℕ) : Finset (σ → ℕ) :=
  S.filter (fun u => degree ω u = r)

def piece (S : Finset (σ → ℕ)) (ω : σ → ℕ) (A : (σ → ℕ) → ℝ)
    (X : σ → ℝ) (r : ℕ) : ℝ :=
  value (layer S ω r) A X

theorem monomial_pos (hX : ∀ i, 0 < X i) (u : σ → ℕ) : 0 < monomial X u :=
  prod_pos fun i _ => pow_pos (hX i) _

theorem monomial_add (X : σ → ℝ) (u v : σ → ℕ) :
    monomial X (u+v) = monomial X u * monomial X v := by
  simp only [monomial,Pi.add_apply,pow_add,prod_mul_distrib]

theorem monomial_scale (X : σ → ℝ) (ω u : σ → ℕ) (z : ℝ) :
    monomial (scale ω z X) u = monomial X u * z ^ degree ω u := by
  simp only [monomial,scale,degree,mul_pow,prod_mul_distrib,← pow_mul,← Finset.prod_pow_eq_pow_sum]

theorem parts (S : Finset (σ → ℕ)) (ω : σ → ℕ) (A : (σ → ℕ) → ℝ)
    (X : σ → ℝ) :
    ∑ r ∈ S.image (degree ω), piece S ω A X r = value S A X := by
  exact sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem (degree ω) hu) _

theorem parts_scale (S : Finset (σ → ℕ)) (ω : σ → ℕ) (A : (σ → ℕ) → ℝ)
    (X : σ → ℝ) (z : ℝ) :
    ∑ r ∈ S.image (degree ω), piece S ω A X r * z^r = value S A (scale ω z X) := by
  rw [← parts S ω A (scale ω z X)]
  refine sum_congr rfl fun r _ => ?_
  unfold piece value
  rw [sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_scale, (mem_filter.mp hu).2, mul_assoc]

theorem piece_nonneg (hX : ∀ i, 0 < X i) (hA : ∀ u ∈ S, 0 ≤ A u) (ω : σ → ℕ) (r : ℕ) :
    0 ≤ piece S ω A X r :=
  sum_nonneg fun u hu => mul_nonneg (hA u (mem_filter.mp hu).1) (monomial_pos hX u).le

theorem piece_pos (hX : ∀ i, 0 < X i) (hA : ∀ u ∈ S, 0 ≤ A u)
    (hu : ∃ u ∈ layer S ω r, 0 < A u) : 0 < piece S ω A X r := by
  obtain ⟨u,hu,h⟩ := hu
  exact sum_pos' (fun v hv => mul_nonneg (hA v (mem_filter.mp hv).1) (monomial_pos hX v).le)
    ⟨u,hu,mul_pos h (monomial_pos hX u)⟩

end
end Theory.KitaevCut.Axes
