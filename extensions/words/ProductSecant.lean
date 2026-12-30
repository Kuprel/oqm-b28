import ProductPair

/-!
# A unit lower bound for the signed secant slope
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

variable {u v : Cube n → ℝ}

theorem ratio (ha : 0 < a) (hab : a ≤ b) (hu : Good (D a n) u s)
    (hv : Good (D b n) v t) (h : Test n a b) :
    (s+2)/(1+a) ≤ (t+2)/(1+b) := by
  have hb := ha.trans_le hab
  have hz := mul_nonneg (sub_nonneg.mpr hab) (comparison ha hb hu hv h)
  rw [identity ha hu hv] at hz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hz (overlap ha hb hu hv))

theorem slope_bound (ha : 0 < a) (hab : a ≤ b) (hu : Good (D a n) u s)
    (hv : Good (D b n) v t) (h : Test n a b) :
    b-a ≤ t-s := by
  have hq := ratio ha hab hu hv h
  have hb := ha.trans_le hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hq
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+a)
  nlinarith only [hq,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (ground_ge ha hu))]

theorem excludes (ha : 0 < a) (hab : a < b) (h : Test n a b)
    (ra : (D a n).det = 0) : (D b n).det ≠ 0 := by
  intro rb
  obtain ⟨u,hu⟩ := root_witness ha ra
  obtain ⟨v,hv⟩ := root_witness (ha.trans hab) rb
  linarith only [hab,slope_bound ha hab.le hu hv h]

theorem obstruction (ha : 0 < a) (hab : a < b)
    (ra : (D a n).det = 0) (rb : (D b n).det = 0) :
    ∃ m k : ℕ, column a n m ⬝ᵥ (form n *ᵥ column b n k) < 0 := by
  by_contra! h
  exact excludes ha hab h ra rb

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (ok : ∀ N : ℕ, ∃ n ≥ N, ∀ a b : ℝ, 0 < a → a < b → Test n a b) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_at_most_two hp
  intro N
  obtain ⟨n,hn,h⟩ := ok N
  exact ⟨n,hn,fun a b _ ha hab _ ra rb => (excludes ha hab (h a b ha hab) ra rb).elim⟩


end
end Theory.KitaevCut.Products
