import TiltFieldTest

/-!
# Restriction to the configurations with one designated bit empty
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

noncomputable def take : (n : ℕ) → ℕ → Matrix (Cube n) (Cube (n+1)) ℝ
  | n,0 => fromCols (1 : Mat n) 0
  | 0,_+1 => 0
  | n+1,i+1 => fromBlocks (take n i) 0 0 (take n i)

theorem start (n : ℕ) : (take n 0)ᵀ = fromRows (1 : Mat n) (0 : Mat n) := by
  rw [take]
  ext x y
  cases x with
  | inl x =>
    change (1 : Mat n) y x = (1 : Mat n) x y
    simp [Matrix.one_apply,eq_comm]
  | inr => rfl

theorem select_pos (hi : i < n+1) {v : Cube (n+1) → ℝ} (hv : ∀ x, 0 < v x) :
    ∀ x, 0 < (take n i *ᵥ v) x := by
  induction i generalizing n with
  | zero =>
    rw [take]
    change Cube n ⊕ Cube n → ℝ at v
    change ∀ x, 0 < (fromCols (1 : Mat n) (0 : Mat n) *ᵥ v) x
    rw [fromCols_mulVec,one_mulVec,zero_mulVec,add_zero]
    exact fun x => hv (Sum.inl x)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      change Cube (n+1) ⊕ Cube (n+1) → ℝ at v
      change ∀ x, 0 < (fromBlocks (take n i) 0 0 (take n i) *ᵥ v) x
      rw [fromBlocks_mulVec,zero_mulVec,add_zero,zero_mulVec,zero_add]
      rintro (x|x)
      · exact ih (Nat.lt_of_succ_lt_succ hi) (v := v ∘ Sum.inl) (fun _ => hv _) x
      · exact ih (Nat.lt_of_succ_lt_succ hi) (v := v ∘ Sum.inr) (fun _ => hv _) x

theorem onto (hi : i < n+1) : take n i * (take n i)ᵀ = 1 := by
  induction i generalizing n with
  | zero =>
    rw [start,take]
    change fromCols (1 : Mat n) (0 : Mat n) * fromRows (1 : Mat n) (0 : Mat n) = 1
    rw [fromCols_mul_fromRows]
    simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      change fromBlocks (take n i) 0 0 (take n i) * (fromBlocks (take n i) 0 0 (take n i))ᵀ = 1
      rw [fromBlocks_transpose,fromBlocks_multiply]
      simp [ih (Nat.lt_of_succ_lt_succ hi)]

end
end Theory.KitaevCut.HalfSite
