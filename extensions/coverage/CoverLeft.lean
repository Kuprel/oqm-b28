import CoverLength

/-!
# What the first position measures at short lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def startIndex (k : ℕ) := (9*k+99)/100

theorem left_index (hn : 1 < n) (hk : 15 ≤ k) (h : (k:ℝ) ≤ minimumLength n) :
    left n k = startIndex k := by
  have hi : inspected k (startIndex k) := by unfold inspected startIndex;omega
  have hh : startIndex k ∈ high n k :=
    at_high.mpr ⟨hi,(only_high hn (by omega) h hi).le⟩
  have hs : (high n k).Nonempty := ⟨_,hh⟩
  rw [Odds.left,dite_eq_left hs]
  refine le_antisymm (Finset.min'_le _ _ hh) ?_
  have he := (at_high.mp (Finset.min'_mem (high n k) hs)).1.1
  unfold startIndex
  omega

theorem first_share (hk : 0 < k) :
    9/100 ≤ share k (startIndex k) ∧ share k (startIndex k) ≤ 9/100 + 1/k := by
  have g : (0:ℝ) < k := by positivity
  have hp : 9*(k:ℝ) ≤ 100*startIndex k := by
    exact_mod_cast (show 9*k ≤ 100*startIndex k by unfold startIndex;omega)
  have hq : 100*(startIndex k:ℝ) ≤ 9*k+100 := by
    exact_mod_cast (show 100*startIndex k ≤ 9*k+100 by unfold startIndex;omega)
  unfold share
  constructor
  · rw [le_div_iff₀ g]
    linarith only [hp]
  · rw [div_le_iff₀ g,add_mul,div_mul_cancel₀ _ g.ne']
    linarith only [hq]

theorem start_limit : Tendsto (fun k => share k (startIndex k)) atTop (𝓝 (9/100)) := by
  have h : Tendsto (fun k : ℕ => (9/100:ℝ) + 1/k) atTop (𝓝 (9/100)) := by
    simpa using (tendsto_const_nhds (x:=(9/100:ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hk => (first_share hk).1)
    ((eventually_gt_atTop 0).mono fun _ hk => (first_share hk).2)

end
end Theory.KitaevCut.Cover
