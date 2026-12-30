import ProductGrid

/-!
# The integer test and the obstruction to a single transition
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def entry (n m k i j : ℕ) : ℤ :=
  row n m i ⬝ᵥ (gap n *ᵥ row n k j)

def Profile (n : ℕ) : Prop :=
  ∀ m k i j : ℕ, i ≤ m → j ≤ k → 0 ≤ entry n m k i j

theorem lift_entry (n m k i j : ℕ) :
    (entry n m k i j : ℝ) = up (row n m i) ⬝ᵥ (form n *ᵥ up (row n k j)) := by
  change coe (entry n m k i j) = _
  rw [entry,coe.map_dotProduct]
  change up (row n m i) ⬝ᵥ up (gap n *ᵥ row n k j) = _
  rw [up_vec,lift_gap]

theorem test_of_profile (ha : 0 ≤ a) (hb : 0 ≤ b) (ok : Profile n) : Test n a b := by
  intro m k
  rw [expand,expand,sum_dotProduct,mulVec_sum]
  apply Finset.sum_nonneg
  intro i hi
  rw [dotProduct_sum]
  apply Finset.sum_nonneg
  intro j hj
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,← lift_entry,smul_eq_mul,smul_eq_mul]
  have h := ok m k i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact mul_nonneg (pow_nonneg ha _) (mul_nonneg (pow_nonneg hb _) (by exact_mod_cast h))

theorem unique_root (ok : Profile n) (ha : 0 < a) (hb : 0 < b)
    (ra : (D a n).det = 0) (rb : (D b n).det = 0) : a = b := by
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (excludes ha ab (test_of_profile ha.le hb.le ok) ra rb).elim
  · exact ab
  · exact (excludes hb ab (test_of_profile hb.le ha.le ok) rb ra).elim

theorem single_of_profiles (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (ok : ∀ N : ℕ, ∃ n ≥ N, Profile n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single hp
  intro N
  obtain ⟨n,hn,h⟩ := ok N
  exact ⟨n,hn,fun _ _ ha ab => test_of_profile ha.le (ha.trans ab).le h⟩

theorem eventual_witness (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∃ m k i j : ℕ, i ≤ m ∧ j ≤ k ∧ entry n m k i j < 0 := by
  have h := mt (single_of_profiles hp) fail
  unfold Profile at h
  push Not at h
  exact eventually_atTop.mpr h

end
end Theory.KitaevCut.Products
