import CutLocation
import CutEnergy

/-!
# From a localized root to a lower bound for the parameter derivative

The input vector is normalized. A unit vector near its span and in the
positive orthant must be near the vector itself.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

variable {u v w : Cube n → ℝ} {r B b : ℝ}

theorem dot_cauchy (u v : Cube n → ℝ) :
    (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

theorem close_of_projected (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1)
    (hp : 0 ≤ u ⬝ᵥ w) (h : (u - r • w) ⬝ᵥ (u - r • w) ≤ B) :
    (u - w) ⬝ᵥ (u - w) ≤ 2 * B := by
  have a := dot_cauchy u w
  rw [hu,hw] at a
  have e : u ⬝ᵥ w ≤ 1 := by nlinarith
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hu,hw,dotProduct_comm w u] at h ⊢
  nlinarith [sq_nonneg (r-u ⬝ᵥ w),mul_le_mul_of_nonneg_left e hp]

theorem compare_direction (hv : v ⬝ᵥ v = 1)
    (hb : 0 ≤ b) (h : ((u - w) ⬝ᵥ (u - w)) * ((n:ℝ)+1) ≤ b^2) :
    w ⬝ᵥ (direction n *ᵥ v) - b ≤ u ⬝ᵥ (direction n *ᵥ v) := by
  have a := dot_cauchy (u-w) (direction n *ᵥ v)
  have e := direction_norm v
  rw [q,hv,mul_one] at e
  rw [e] at a
  have z := (abs_le.mp ((sq_le_sq.mp (a.trans h)).trans_eq (abs_of_nonneg hb))).1
  rw [sub_dotProduct] at z
  linarith

/-- Data for the angular part of the uniqueness criterion. -/
structure Angle (n : ℕ) (c d b : ℝ) (w : Cube n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  unit : w ⬝ᵥ w = 1
  nonneg : 0 ≤ b
  bound : ∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
    ((u - w) ⬝ᵥ (u - w)) * ((n:ℝ)+1) ≤ b^2
  width : ∀ t : ℝ, 0 < t → (D t n).det = 0 → |t-c| ≤ d

theorem angle_of_flow {H : Mat n} {a : Cube n → ℝ} {L K ε : ℝ}
    (he : Enclosure c d H w a) (hc : 0 < c)
    (hw : ∀ i, 0 < w i) (hu : w ⬝ᵥ w = 1) (hk : 0 ≤ K) (hb : 0 ≤ b)
    (v : Flow (D c n * D c n) w L K (vac n))
    (hrow : ∀ i, -ε * w i ≤ ((D c n * D c n) *ᵥ w) i)
    (hbudget : 4 * L * K * (((n:ℝ)+1)*d^2 + ε) * ((n:ℝ)+1) ≤ b^2) :
    Angle n c d b w := by
  refine ⟨hw,hu,hb,?_,fun _ => he.covers⟩
  intro t ht hr u h
  have hl : 0 ≤ L := le_trans (by positivity) (v.height (vac n))
  have nz : 0 ≤ (n:ℝ)+1 := by positivity
  have st := site hc n
  have sy : (D c n * D c n)ᵀ = D c n * D c n := by rw [transpose_mul,st.dsym]
  obtain ⟨r,hm⟩ := v.poincare sy st.neg hw hk hrow u
  rw [← q_eq st.dsym,root_quadratic h,h.unit,mul_one] at hm
  have hp : 0 ≤ u ⬝ᵥ w :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (h.nonneg i) (hw i).le)
  have hz := close_of_projected h.unit hu hp hm
  have hd : (c-t)^2 ≤ d^2 := by
    rw [sq_le_sq,abs_sub_comm]
    exact (he.covers ht hr).trans (le_abs_self d)
  refine (mul_le_mul_of_nonneg_right hz nz).trans (le_trans ?_ hbudget)
  have hx := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 4 * L * K * ((n:ℝ)+1)^2 by positivity)
  linarith

end
end Theory.KitaevCut.Localization
