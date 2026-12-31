import TurnTest

/-!
# The boundary and cross term tests separately
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

/-- Test only consecutive cut sizes, in the interiors of both root ranges. -/
def Test (n : ℕ) (K : ℝ) : Prop :=
  ∀ (t r : ℝ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ),
    0 < t → t < r → r ≤ 1 →
    t ∈ Ioo (firstRoot n) (lastRoot n) → r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) →
    Good (D t n) u 0 → Good (D r (n+1)) v 0 →
    -((direction n *ᵥ u) ⬝ᵥ kept v) ≤ K*((n:ℝ)+1) * (u ⬝ᵥ added v) ∨
    1 ≤ K*weight n * boundary u v

theorem test_excludes (h : Test n K) : ¬ Pattern n K := by
  rintro ⟨t,r,u,v,ht,htr,hr,xt,xr,hu,hv,_,_,_,h₂,h₃⟩
  exact (h t r u v ht htr hr xt xr hu hv).elim h₂.not_ge h₃.not_ge

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_of_test (hK : 0 ≤ K) (h : ∀ᶠ n in atTop, Test n K) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  single_of_large_set hp (large_of_cofinal {n | Test n K} h) hK
    (fun _ hn => test_excludes hn)

theorem single_of_boundary (hK : 0 ≤ K)
    (test : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ),
      0 < t → t < r → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
      1 ≤ K*weight n * boundary u v) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_test hp hK
  filter_upwards [test] with n hn
  exact fun t r u v ht ht' _ _ _ hu hv => .inr (hn t r u v ht ht' hu hv)

theorem single_of_cross (hK : 0 ≤ K)
    (test : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ),
      0 < t → t < r → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
      -((direction n *ᵥ u) ⬝ᵥ kept v) ≤ K*((n:ℝ)+1) * (u ⬝ᵥ added v)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_test hp hK
  filter_upwards [test] with n hn
  exact fun t r u v ht ht' _ _ _ hu hv => .inl (hn t r u v ht ht' hu hv)

end
end Theory.KitaevCut.Turn
