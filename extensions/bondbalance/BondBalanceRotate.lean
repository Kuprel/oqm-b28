import WeakArmTest

/-! A real skew matrix at the separating bond. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
noncomputable def rot : (n : ℕ) → ℕ → Mat n
  | 0, _ => 0
  | n+1, 0 => (fromBlocks 0 1 (-1) 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
  | n+1, i+1 => OneField.pad (rot n i)

theorem skew (n i : ℕ) : (rot n i)ᵀ = -rot n i := by
  induction n generalizing i with
  | zero => simp [rot]
  | succ n ih =>
    cases i with
    | zero =>
      change (fromBlocks 0 1 (-1) 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)ᵀ =
        -fromBlocks 0 1 (-1) 0
      rw [fromBlocks_transpose]
      simp [fromBlocks_neg]
    | succ i =>
      change (fromBlocks (rot n i) 0 0 (-rot n i))ᵀ = -fromBlocks (rot n i) 0 0 (-rot n i)
      rw [fromBlocks_transpose]
      simp [ih,fromBlocks_neg]

theorem sq (idx : i < n) : rot n i * rot n i = -1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      suffices goal : (fromBlocks 0 1 (-1) 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
        fromBlocks 0 1 (-1) 0 = (-1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [fromBlocks_multiply,← fromBlocks_one,fromBlocks_neg]
      simp
    | succ i =>
      change fromBlocks (rot n i) 0 0 (-rot n i) * fromBlocks (rot n i) 0 0 (-rot n i)
        = (-1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      rw [fromBlocks_multiply,← fromBlocks_one,fromBlocks_neg]
      simp [ih (Nat.lt_of_succ_lt_succ idx)]

theorem cross (i : ℕ) (u v : V n) :
    u ⬝ᵥ (rot n i *ᵥ v) = -((rot n i *ᵥ u) ⬝ᵥ v) := by
  rw [dotProduct_mulVec,← mulVec_transpose,skew,neg_mulVec,neg_dotProduct]

theorem perp (i : ℕ) (u : V n) : u ⬝ᵥ (rot n i *ᵥ u) = 0 := by
  have e := cross i u u
  rw [dotProduct_comm _ u] at e
  linarith

theorem isometry (idx : i < n) (u v : V n) :
    (rot n i *ᵥ u) ⬝ᵥ (rot n i *ᵥ v) = u ⬝ᵥ v := by
  rw [cross,mulVec_mulVec,sq idx,neg_mulVec,one_mulVec,neg_dotProduct,neg_neg]

end
end Theory.KitaevCut.BondBalance
