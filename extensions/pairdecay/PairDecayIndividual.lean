import PairDecayCoefficient

/-!
# No single coefficient can carry a fixed share of the total excess
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

def Limited (n k : ℕ) (M t : ℝ) : Prop :=
  ∀ i : ℕ, Real.sqrt k * amplitude (chosenEmpty n k) (chosenSingle n k) i t ≤
    M * (growth n t)^(2*k)

theorem individual (hn : 0 < n) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 0 < k → Limited n k M t ∧
      ∀ i : ℕ, Real.sqrt k * ((bothStarts n k).coeff i:ℝ) * t^i ≤ M * (growth n t)^(2*k) := by
  obtain ⟨c,M,hc,hM,h⟩ := arc hn ht
  refine ⟨M/(2*Real.sqrt c),by positivity,fun k hk => ?_⟩
  have hg := growth_pos ht n
  have hp : 0 ≤ M*(growth n t)^(2*k) := by positivity
  obtain ⟨h1,h2⟩ := h k
  constructor
  · intro i
    rw [div_mul_eq_mul_div]
    exact arc_coefficient ht hc hp hk h1 i
  intro i
  rw [div_mul_eq_mul_div]
  simpa only [amplitude,coeff_zero,Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg ((bothStarts n k).coeff i) : (0:ℝ) ≤ _),
    mul_assoc] using arc_coefficient ht hc hp hk h2 i

theorem eventual (hn : 0 < n) (ht : 0 < t) :
    ∃ M : ℕ, ∀ k : ℕ, 0 < k → Limited n k M t := by
  obtain ⟨M,_,h⟩ := individual hn ht
  obtain ⟨B,hB⟩ := exists_nat_ge M
  exact ⟨B,fun k hk i => ((h k hk).1 i).trans
    (mul_le_mul_of_nonneg_right hB (pow_pos (growth_pos ht n) _).le)⟩

end
end Theory.KitaevCut.PairDecay
