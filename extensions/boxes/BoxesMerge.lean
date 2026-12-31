import BoxesFlip

/-!
# Merging the two colors recovers the marked count
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem merged (n k : ℕ) : polynomial n k = eval X (color n k) := by
  have he : (polynomial n k).map (Nat.castRingHom ℝ) =
      (eval X (color n k)).map (Nat.castRingHom ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ici_infinite (0:ℝ)).mono
    intro t _
    change value t (polynomial n k) = value t (eval X (color n k))
    rw [polynomial_value,← same_paths,← color_plug,← atOne_eval,← eval₂_at_apply]
    have e : atOne t X = t := eval₂_X _ _
    rw [e]
    rfl
  ext j
  exact Nat.cast_injective (R := ℝ) (by
    simpa only [coeff_map,Nat.coe_castRingHom] using congrArg (fun F : ℝ[X] => F.coeff j) he)

theorem split_count (n k j : ℕ) :
    Survival.count n k j = ∑ i ∈ Finset.range (k+1),
      if i ≤ j then entry n k i (j-i) else 0 := by
  rw [Survival.count,merged,as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (color_left n k)),
    eval_finsetSum,finsetSum_coeff]
  simp only [eval_mul,eval_C,eval_pow,eval_X,coeff_mul_X_pow',entry,cell]

end
end Theory.KitaevPauli.Ring.Boxes
