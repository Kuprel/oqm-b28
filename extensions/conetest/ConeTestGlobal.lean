import ConeTestRun
import Interval98Bracket

/-!
# Interval comparison for an unbounded sequence of free bit counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem single (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N,
      MonotoneOn (fun x => x * signal x n) (Icc (98/1000) (174/1000))) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  refine single_of_tail hp (fun e t he het ht => ?_)
  rcases le_total e (98/1000) with hl|hl
  · suffices bulk e = 0 by
      obtain ⟨K,hK,hc⟩ := compare_zero he (he.trans het) this
      exact ⟨K,hK,fun N => ⟨N,le_rfl,hc N⟩⟩
    unfold bulk
    apply Theory.KitaevCut.Count.Interval98.zero
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  have hr := ht.trans_lt Theory.KitaevCut.Count.Interval98.bracket.2.2.1
  have hr' : t ≤ 174/1000 := by linarith
  refine ⟨t/e,div_nonneg (he.trans het).le he.le,fun N => ?_⟩
  obtain ⟨n,hn,hm⟩ := h N
  have hh := hm (show e ∈ Set.Icc (98/1000) (174/1000) from ⟨hl,het.le.trans hr'⟩)
    (show t ∈ Set.Icc (98/1000) (174/1000) from ⟨hl.trans het.le,hr'⟩) het.le
  refine ⟨n,hn,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm _ e]
  exact hh

theorem single_of_matrices
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ X : Mat n, Cert (98/1000) (174/1000) X) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single hp
  intro N
  obtain ⟨n,hn,X,hX⟩ := h N
  exact ⟨n,hn,(ConeTest.strict (by norm_num) hX).monotoneOn⟩

end
end Theory.KitaevCut.ConeTest
