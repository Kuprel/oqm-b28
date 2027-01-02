import BondBalanceAction

/-! The mixed identity equates opposite local flips, with no parity sign on earlier bits. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
noncomputable def flow : (n : ℕ) → ℕ → V n → V n → ℝ
  | 0, _, _, _ => 0
  | n+1, 0, u, v => lo u ⬝ᵥ (T n *ᵥ hi v)
  | n+1, i+1, u, v => flow n i (lo u) (lo v) + flow n i (hi u) (hi v)

theorem start (x : V (n+1)) :
    lo (rot (n+1) 0 *ᵥ x) = hi x ∧ hi (rot (n+1) 0 *ᵥ x) = -lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks 0 1 (-1) 0) *ᵥ x) ∘ Sum.inl = _ ∧
    ((fromBlocks 0 1 (-1) 0) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_mulVec,zero_add,
    add_zero,neg_mulVec,one_mulVec,one_mulVec]
  exact ⟨rfl,rfl⟩

theorem step (i : ℕ) (x : V (n+1)) :
    lo (rot (n+1) (i+1) *ᵥ x) = rot n i *ᵥ lo x ∧
    hi (rot (n+1) (i+1) *ᵥ x) = -(rot n i *ᵥ hi x) := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (rot n i) 0 0 (-rot n i)) *ᵥ x) ∘ Sum.inl = _ ∧
    ((fromBlocks (rot n i) 0 0 (-rot n i)) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_mulVec,zero_add,
    add_zero,neg_mulVec]
  exact ⟨rfl,rfl⟩

theorem parts (u v : V (n+1)) :
    u ⬝ᵥ v = lo u ⬝ᵥ lo v + hi u ⬝ᵥ hi v := dot_sum u v

theorem current (n i : ℕ) (u v : V n) :
    u ⬝ᵥ (skip n i *ᵥ (rot n i *ᵥ v)) = flow n i u v - flow n i v u := by
  induction n generalizing i with
  | zero => simp [rot,flow]
  | succ n ih =>
    cases i with
    | zero =>
      rw [parts,skip_start_lo,skip_start_hi,(start v).1,(start v).2,mulVec_neg,
        dotProduct_neg,flow,flow,symm_dot (site zero_lt_one n).tsym (lo v),
        dotProduct_comm _ (hi u),sub_eq_add_neg]
    | succ i =>
      rw [parts,skip_lo,skip_hi,(step i v).1,(step i v).2,mulVec_neg,
        neg_neg,ih,ih,flow,flow]
      ring

theorem equal (ht : 0 < t) (hh : 0 < h) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) : flow n i u v = flow n i v u := by
  rw [← sub_eq_zero,← current]
  exact vanishing ht hh hu hv

end
end Theory.KitaevCut.BondBalance
