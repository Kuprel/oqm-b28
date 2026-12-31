import ReachDistance

/-!
# A forced loss beyond the square-root scale
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- Largest integer m with 8m² ≤ n. -/
def initial (n : ℕ) := Nat.sqrt (n / 8)

theorem initial_le (n : ℕ) : 8*(initial n)^2 ≤ n := by
  rw [initial,Nat.mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 8)]
  rw [sq]
  exact Nat.sqrt_le _

theorem initial_lt (n : ℕ) : n < 8*(initial n + 1)^2 := by
  rw [initial,Nat.mul_comm,← Nat.div_lt_iff_lt_mul (by decide : 0 < 8)]
  rw [sq]
  exact Nat.lt_succ_sqrt _

theorem late (ht : 0 < t) (ht1 : t ≤ 1) {u : Vec n} (hu : Good (D t n) u 0)
    (hσ : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ k > 0, n < 8*(k+1)^2 ∧ ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  obtain ⟨k,hk,hl⟩ := losses ht hu hσ (start_pos ht ht1 hu (initial_le n))
  have hp : k ≠ 0 := by
    rintro rfl
    obtain ⟨j,hj⟩ := hl.exists
    exact hj (first_pass ht.le n _)
  refine ⟨k,Nat.pos_of_ne_zero hp,(initial_lt n).trans_le ?_,hl⟩
  gcongr

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioo (firstRoot n) (lastRoot n),
      t ∈ Ioc (0:ℝ) 1 ∧ (D t n).det = 0 ∧
        ∃ k > 0, n < 8*(k+1)^2 ∧ ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  obtain ⟨N,z,hz⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr h)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := hz.falls j
  obtain ⟨u,hu,hs⟩ := h1.nonpositive
  exact ⟨_,hz.inside j,⟨h1.pos,hz.bounded _⟩,h1.singular,late h1.pos (hz.bounded j) hu hs⟩

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      t ∈ Ioc (0:ℝ) 1 → (D t n).det = 0 →
        ∀ k > 0, n < 8*(k+1)^2 → ∃ᶠ j in atTop, Pass n k (2*j) t) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨n,hn,t,ht,ht',hd,k,hk,hs,hl⟩ := (test.and_eventually (necessary hp he)).exists
  obtain ⟨j,hj,hm⟩ := ((hn t ht ht' hd k hk hs).and_eventually hl).exists
  exact hm hj

end
end Theory.KitaevCut.Reach
