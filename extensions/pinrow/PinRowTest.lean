import PinRowEscape

/-!
# A test using only two successive integers at a time
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open UnsolvedTargets.Kitaev

theorem marked_pos (hn : 0 < n) : 0 < marked n (vac n) (vac n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [marked,vac,fromBlocks_apply₁₁,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq]
    exact Nat.add_pos_right _ (by decide : 0 < (4:ℕ) • (1:ℕ))

theorem all_pos (hn : 0 < n) (hj : j ≤ k) : 0 < home n k j := by
  induction k generalizing j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; exact home_pos n 0
  | succ k ih =>
    cases j with
    | zero => exact home_pos n (k+1)
    | succ j =>
      rw [home,column,Pi.add_apply]
      refine Nat.add_pos_right _ ?_
      rw [mulVec,dotProduct]
      exact (Nat.mul_pos (marked_pos hn) (ih (Nat.le_of_succ_le_succ hj))).trans_le
        (single_le_sum (f := fun i => marked n (vac n) i * column n k j i)
          (fun _ _ => Nat.zero_le _) (mem_univ (vac n)))

def Adjacent (n k : ℕ) :=
  ∀ i < k, away n k i * home n k (i+1) ≤ home n k i * away n k (i+1)

theorem order_of_adjacent (hn : 0 < n) (ha : Adjacent n k) (hij : i ≤ j) (hj : j ≤ k) :
    (away n k i : ℝ) / home n k i ≤ (away n k j : ℝ) / home n k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' := Nat.le_of_succ_le hj
    refine (ih hj').trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast all_pos hn hj') (by exact_mod_cast all_pos hn hj),
      mul_comm (away n k (j+1) : ℝ)]
    exact_mod_cast ha j hj

theorem rule_of_adjacent (hn : 0 < n) (ha : Adjacent n k) : Rule n k 1 := by
  intro i hi j hj hij
  have h := order_of_adjacent hn ha hij.le hj
  rw [div_le_div_iff₀ (by exact_mod_cast all_pos hn hi) (by exact_mod_cast all_pos hn hj)] at h
  simp only [total,Nat.cast_add]
  linarith only [h]

theorem single_of_adjacent
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, ∃ᶠ k in atTop, Adjacent n (2*k)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_constant (K := 1) hp
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  exact fun n hn => ⟨le_rfl,hn.1.mono (fun _ hk => rule_of_adjacent hn.2 hk)⟩

end
end Theory.KitaevCut.PinRow
