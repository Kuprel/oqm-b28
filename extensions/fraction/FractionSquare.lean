import FractionTransfer

/-!
# At square length, a return to positive density forces a linear decrease
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

/-- At some size at least q the earlier fraction is at most N/q times
the later one for every pair of indices. -/
def sublinear : Prop :=
  ∀ q : ℕ, 0 < q → ∃ n : ℕ, Drops n ((n+3)^2) (n+3) q

theorem weaken {q : ℕ} (h : Drops n l (n+3) (2*q)) :
    Drops n l (n+2) q := by
  have hn := h.1
  refine ⟨by omega,fun i j hi hj => ?_⟩
  have he := h.2 i j hi hj
  rw [mul_assoc] at he
  have ht := Nat.mul_le_mul_right (ret n l j * count n l i) (show n+3 ≤ 2*(n+2) by omega)
  rw [mul_assoc 2] at ht
  exact Nat.le_of_mul_le_mul_left (he.trans ht) (by decide)

theorem sublinear.relaxed (h : sublinear) : Fraction.relaxed := by
  intro q hq
  obtain ⟨n,hn⟩ := h (2*q) (by omega)
  exact ⟨n,(n+3)^2,n+2,by omega,by nlinarith,weaken hn⟩

theorem single_of_sublinear (h : sublinear)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  single_of_relaxed h.relaxed hp hpos

/-- The size and row length can be chosen after q is fixed. -/
theorem forced_drop (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β)
    (hz : densityE α = 0) (hp : 0 < densityE β) :
    ∃ q : ℕ, 0 < q ∧ ∀ n l m : ℕ, q ≤ m → m ≤ n+3 → (n+3)*m < l →
      ∃ i j : ℕ, i < j ∧ j ≤ l ∧
        m * (ret n l j * count n l i) < q * (ret n l i * count n l j) := by
  have hn : ¬relaxed := fun h => hp.ne' (zero_transfer h ha hb hab hz)
  unfold relaxed at hn
  push Not at hn
  obtain ⟨q,hq,h⟩ := hn
  refine ⟨q,hq,fun n l m hm hs hl => ?_⟩
  by_contra! he
  exact h n l m hs hl ⟨hm,he⟩

end
end Theory.KitaevPauli.Ring.Fraction
