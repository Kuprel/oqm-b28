import ArrowEndpoint

/-!
# One insertion position must lose at every sufficiently large cut
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem forced_at (ht : 0 < t) {u : Vec n} (hu : Good (D t n) u 0)
    (hσ : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ k > 0, ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  have hp : 0 < flow t 0 u := by
    rw [flow_zero]
    exact hu.pos (site ht n).neg (site ht n).conn _
  obtain ⟨k,_,hk⟩ := losses ht hu hσ hp
  refine ⟨k,Nat.pos_of_ne_zero ?_,hk⟩
  rintro rfl
  obtain ⟨j,hj⟩ := hk.exists
  exact hj (first_pass ht.le n _)

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioo (firstRoot n) (lastRoot n),
      t ∈ Ioc (0:ℝ) 1 ∧ (D t n).det = 0 ∧ ∃ k > 0, ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  obtain ⟨N,z,hz⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr h)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := hz.falls j
  obtain ⟨u,hu,hs⟩ := h1.nonpositive
  exact ⟨_,hz.inside j,⟨h1.pos,hz.bounded _⟩,h1.singular,forced_at h1.pos hu hs⟩

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      t ∈ Ioc (0:ℝ) 1 → (D t n).det = 0 → ∀ k > 0, ∃ᶠ j in atTop, Pass n k (2*j) t) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨n,hn,t,ht,ht',hd,k,hk,hl⟩ := (test.and_eventually (necessary hp he)).exists
  obtain ⟨j,hj,hm⟩ := ((hn t ht ht' hd k hk).and_eventually hl).exists
  exact hm hj

end
end Theory.KitaevCut.Arrow
