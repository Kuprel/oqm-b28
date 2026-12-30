import CutWalsh
import CutUnique

/-!
# A sufficient condition at one kernel vector

The correction may depend on the size. It suffices to move the direction
at one singular parameter into the nonnegative orthant, with a single
strict entry, modulo the reflected difference.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

def Ray (n : ℕ) : Prop :=
  ∃ c : ℝ, ∃ w a : Cube n → ℝ, D c n *ᵥ w = 0 ∧
    (∀ i, 0 ≤ slack (walsh n) w a i) ∧ (∃ i, 0 < slack (walsh n) w a i)

theorem Ray.unique (h : Ray n) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := by
  obtain ⟨c,w,a,hw,hz,i,hi⟩ := h
  have all : ∀ s : ℝ, 0 < s → (D s n).det = 0 → s = c := by
    intro s hs hr
    obtain ⟨u,hu⟩ := root_witness hs hr
    have hz' : 0 < u ⬝ᵥ slack (walsh n) w a :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hu.nonneg j) (hz j))
        ⟨i,Finset.mem_univ i,mul_pos (positive hs hu i) hi⟩
    rw [slack_dot (walsh_sweep n) hs hu] at hz'
    have hp : 0 < u ⬝ᵥ (direction n *ᵥ w) := by linarith
    have key := pairing hs hu c w
    rw [hw,dotProduct_zero,zero_add] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hp.ne')
  obtain ⟨hs,hr⟩ := (firstRoot_least n).1
  exact ⟨firstRoot n,⟨hs,hr⟩,fun t ht => (all t ht.1 ht.2).trans (all _ hs hr).symm⟩

theorem single_of_rays {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hc : ∀ N : ℕ, ∃ n ≥ N, Ray n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_at_most_two hp
  intro N
  obtain ⟨n,hn,h⟩ := hc N
  refine ⟨n,hn,?_⟩
  intro a b _ ha hab _ ra rb _
  exact hab.ne (h.unique.unique ⟨ha,ra⟩ ⟨ha.trans hab,rb⟩)

end
end Theory.KitaevCut.Localization
