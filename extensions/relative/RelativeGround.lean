import RelativeTrial

/-!
# The obstruction for signed ground vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Relative
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {a b r s t c d p K x y z k : ℝ}

variable {u : Cube n → ℝ}

theorem direction_lower (hu : u ⬝ᵥ u = 1) :
    -√((n:ℝ)+1) ≤ u ⬝ᵥ (direction n *ᵥ u) := by
  let w := √((n:ℝ)+1)
  have h := dot_self_nonneg (direction n *ᵥ u + w • u)
  have eq := direction_norm u
  have hw : w^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  rw [q,hu,mul_one,← hw] at eq
  have hc := dotProduct_comm (direction n *ᵥ u) u
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,eq,hu,hc] at h
  change -w ≤ _
  apply (mul_le_mul_iff_right₀ (show 0 < w by unfold w; positivity)).mp
  linarith only [h]

theorem signed_drop (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K) (hr : 0 < r)
    (hu : Good (arm t n) u s)
    (h : response t u + 2*K*cost t u ≤ -2*r) :
    r * √((n:ℝ)+1) ≤ s ∧ K*s < √((n:ℝ)+1) ∧
      u ⬝ᵥ (direction n *ᵥ u) + K*s ≤ -r * √((n:ℝ)+1) := by
  have hs := ht.trans_le (signed_lower ht hu)
  let w := √((n:ℝ)+1)
  let d := u ⬝ᵥ (direction n *ᵥ u)
  have hw : w^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hw₀ : 0 < w := by unfold w; positivity
  have lower : -w ≤ d := direction_lower hu.unit
  have upper : s ≤ w := signed_bound ht ht' hu
  rw [response_of_good hu,realized ht hu,level,← signed_signal ht hu] at h
  have main : s*(d + K*s) ≤ -r * w^2 := by
    rw [hw]
    unfold d
    field_simp at h
    linarith only [h]
  have top : d + K*s ≤ -r*w := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [main,mul_le_mul_of_nonneg_left upper (show 0 ≤ r*w by positivity)]
  refine ⟨?_,?_,top⟩
  · change r*w ≤ s
    apply le_of_mul_le_mul_right _ hw₀
    linarith only [main,mul_le_mul_of_nonneg_left lower hs.le,mul_nonneg hK (sq_nonneg s)]
  · change K*s < w
    linarith only [lower,top,mul_pos hr hw₀]

theorem ground_window
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hK : 0 ≤ K) :
    ∃ b c r : ℝ, rootLimit < b ∧ b < c ∧ c < lastLimit ∧ 0 < r ∧
      ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
        ∀ t ∈ Icc b c, ∀ (u : Cube n → ℝ) (s : ℝ), Good (arm t n) u s →
          r * √((n:ℝ)+1) ≤ s ∧ K*s < √((n:ℝ)+1) ∧
            u ⬝ᵥ (direction n *ᵥ u) + K*s ≤ -r * √((n:ℝ)+1) := by
  obtain ⟨b,c,r,hb,hbc,hc,hr,he⟩ := interval hp fail hK
  have one : lastLimit < 1 :=
    (lastLimit_lt 0).trans_le (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  refine ⟨b,c,r,hb,hbc,hc,hr,?_⟩
  filter_upwards [he] with j hj
  refine ⟨hj.1,hj.2.1,fun t ht u s hu => ?_⟩
  have h := (rootLimit_mem.1.trans_lt hb).trans_le ht.1
  apply signed_drop h (ht.2.trans (hc.trans one).le) hK hr hu
  exact hj.2.2 t ht u hu.unit (by rw [realized h hu]; linarith)

end
end Theory.KitaevCut.Relative
