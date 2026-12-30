import RenewalMajorant

/-!
# Change of radius in the quadratic terms

A bound on a mixed product needs one factor at a larger radius. For
earlier corrections the larger radius is farther away, which saves a
factor of 0.82. All constants in this reduction are rational.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Filter Topology Finset
noncomputable section

def discount (i j : ℕ) : ℝ := if i = j then 1 else 0.82

theorem discount_pos (i j : ℕ) : 0 < discount i j := by unfold discount; split <;> norm_num

theorem radius_top (j : ℕ) : radius j ≤ 1.01325 := by
  apply (radius_anti (Nat.zero_le j)).trans
  norm_num [radius]

theorem radius_lt (j : ℕ) : radius (j+1) < radius j := by
  rw [radius, radius, pow_succ]
  linarith [show 0 < (1/2 : ℝ)^j by positivity]

theorem gap (i j : ℕ) (h : i ≤ j) :
    0.000375 * (1/2 : ℝ)^i ≤ (discount i j)^2 * (radius i - radius (j+1)) := by
  by_cases he : i = j
  · subst j
    simp only [discount, ↓reduceIte, radius, pow_succ]
    exact le_of_eq (by ring)
  · have h1 := radius_anti (show i+2 ≤ j+1 by omega)
    simp only [radius, pow_add] at h1
    simp only [discount, he, ↓reduceIte, radius, pow_add]
    linarith [show 0 < (1/2 : ℝ)^i by positivity]

theorem scale_gap (i j : ℕ) (h : i ≤ j) :
    (radius i)^2 ≤ (discount i j * scale i)^2 * ((radius i)^2 - (radius (j+1))^2) := by
  have h1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.415^2 * (1/2)) (n := i)
  have h2 : (1.01325 : ℝ)^2 ≤
      (37 * (1.415:ℝ)^i)^2 * (0.000375 * (1/2)^i) * (2 * 1.0125) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul] at h1
    rewrite [mul_pow 37]
    linarith
  have h3 : 2 * 1.0125 ≤ radius i + radius (j+1) := by
    linarith [radius_gt i, radius_gt (j+1)]
  have h4 := mul_le_mul (gap i j h) h3 (by norm_num)
    ((show 0 ≤ 0.000375 * (1/2:ℝ)^i by positivity).trans (gap i j h))
  refine (pow_le_pow_left₀ (radius_pos _) (radius_top i) 2).trans (h2.trans ?_)
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (scale i))
  unfold scale at *
  linarith

/-- The two norm estimates of Section 19. The variable d is any
nonnegative upper bound for 1 / sqrt(1-(r/t)^2). -/
structure SplitBounds (e B : ℝ) : Prop where
  mixed : ∀ {r t d u v a b}, 1.0125 ≤ r → r < t → t ≤ 1.01325 →
    0 ≤ d → t^2 ≤ d^2 * (t^2 - r^2) → Step u → Step v →
    AtMost t a u → AtMost r b v →
    AtMost r (B*d*a*b) (bil e u v) ∧ AtMost r (B*d*a*b) (bil e v u)
  same : ∀ {r t d u a}, 1.0125 ≤ r → r < t → t ≤ 1.01325 →
    0 ≤ d → t^2 ≤ d^2 * (t^2 - r^2) → Step u → AtMost t a u →
    AtMost r (0.613*B*d*a^2) (bil e u u)

variable {e B M : ℝ} {i j : ℕ} {u W : Series}

def increment (M B : ℝ) (i : ℕ) := x i / (M*B*scale i)

def remainder (M B : ℝ) (i : ℕ) := 0.613*B*scale i*(increment M B i)^2

theorem remainder_bound (hs : SplitBounds e B) (hu : Step u)
    (bu : AtMost (radius i) (increment M B i) u) :
    AtMost (radius (i+1)) (remainder M B i) (bil e u u) := by
  have h := scale_gap i i le_rfl
  simp only [discount, ↓reduceIte, one_mul] at h
  exact hs.same (radius_gt _).le (radius_lt i) (radius_top i) (scale_pos i).le h hu bu

theorem change_bound (hs : SplitBounds e B) (hM : 0 < M) (hB : 0 < B)
    (h : i ≤ j) (hw : Decays W) (hu : Step u)
    (bu : AtMost (radius i) (increment M B i) u) :
    DeltaAt e (radius (j+1)) (2 * discount i j * x i / M) W (W+u) := by
  intro b v hv bv
  have ht := (radius_lt j).trans_le (radius_anti h)
  obtain ⟨h1,h2⟩ := hs.mixed (radius_gt _).le ht (radius_top i)
    (mul_pos (discount_pos i j) (scale_pos i)).le (scale_gap i j h) hu hv bu bv
  rw [derivG_change e v hw (bu.weighted.decay (radius_one i)), add_sub_cancel_left]
  apply (h1.add h2 (radius_pos _)).enlarge
  apply le_of_eq
  unfold increment
  have := scale_pos i
  field_simp
  ring

end
end Theory.KitaevCut.Renewal.Newton
