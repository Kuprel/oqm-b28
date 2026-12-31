import ClusterCount

/-!
# An integer comparison restricted to a fixed range of mark fractions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cluster
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ}

open scoped Classical

def Relevant (k i : ℕ) : Prop := 98*(2*k) < 1049*i ∧ 50000*i < 7973*(2*k)

def count (n k m : ℕ) :=
  ((range (2*k+1)).filter (fun i => Loss n k (allowance m n) i ∧ Relevant k i)).card

theorem relevant_iff (k i : ℕ) :
    Relevant k i ↔ Inside k i (98/1049) (7973/50000) := by
  unfold Relevant Inside
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by norm_num),
    lt_div_iff₀ (by norm_num),mul_comm _ (1049:ℝ),mul_comm _ (50000:ℝ)]
  exact_mod_cast Iff.rfl

theorem count_eq (n k m : ℕ) :
    count n k m = (restricted n k m (98/1049) (7973/50000)).card := by
  unfold count restricted bad
  congr 1
  ext i
  simp only [Finset.mem_filter,relevant_iff,and_assoc]

theorem integer (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop,
      k ≤ B * ((count n k m)^2 * (Nat.log 2 k + 1)) := by
  obtain ⟨r,_,ha,hb,h⟩ := necessary hp fail
  simpa only [Crowding.charge,count_eq] using h _ _ ha hb m

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n in atTop, ∀ B : ℕ, ∃ᶠ k in atTop,
      B * ((count n k m)^2 * (Nat.log 2 k + 1)) < k) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,B,hB⟩ := (test.and_eventually (integer hp h m)).exists
  obtain ⟨k,hk,he⟩ := ((hn B).and_eventually hB).exists
  exact hk.not_ge he

theorem local_test (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ q : ℝ, 98/1049 < q → q < 7973/50000 →
      ∃ a b : ℝ, a < q ∧ q < b ∧ ∃ m : ℕ, ∃ᶠ n in atTop,
        ∀ B : ℕ, ∃ᶠ k in atTop, B * Crowding.charge k (restricted n k m a b).card < k) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨r,_,ha,hb,he⟩ := necessary hp h
  obtain ⟨a,b,hl,hu,m,ht⟩ := test _ ha hb
  obtain ⟨n,hn,B,hB⟩ := (ht.and_eventually (he a b hl hu m)).exists
  obtain ⟨k,hk,hk'⟩ := ((hn B).and_eventually hB).exists
  exact hk.not_ge hk'

end
end Theory.KitaevCut.Cluster
