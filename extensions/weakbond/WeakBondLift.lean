import WeakBondSite

/-! Lifting the link through an arbitrary prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


theorem front_anti (ht : 0 < t) (h : ℝ) (n : ℕ) :
    link t h (n+1) 0 * T (n+1) + T (n+1) * link t h (n+1) 0 =
      (2:ℝ) • (t • (1 : Mat (n+1)) - h • J (n+1)) := by
  have q : skip (n+1) 0 * T (n+1) + T (n+1) * skip (n+1) 0 =
      (2:ℝ) • J (n+1) := by
    change (fromBlocks (T n) 0 0 (T n)) * fromBlocks 0 1 1 0 +
      fromBlocks 0 1 1 0 * fromBlocks (T n) 0 0 (T n) =
        (2:ℝ) • (fromBlocks 0 (T n) (T n) 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
    erw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul]
    simp [two_smul]
  rw [link,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  rw [add_add_add_comm,← smul_add,q,(site ht (n+1)).anti]
  module

theorem front_site (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    Site t (link t h (n+1) 0) (T (n+1)) (h • J (n+1)) := by
  have e := site ht (n+1)
  refine ⟨?_,e.tsym,e.tsq,front_anti ht h n,e.tpos,?_,?_,front_neg ht hh n,front_conn ht hh n⟩
  · rw [link,transpose_add,transpose_smul,e.dsym,skip_symm]
  · intro x y
    exact mul_nonneg hh.1.le (e.jpos x y)
  · intro v
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (e.jle v) hh.1.le).trans
      (mul_le_of_le_one_left (dot_self_nonneg v) hh.2)

theorem lift (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (hi : i < n) :
    ∃ Y, Site t (link t h n i) (T n) Y := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨_,front_site ht hh n⟩
    | succ i =>
      obtain ⟨_,g⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      rw [behind]
      exact ⟨J (n+1),g.step ht⟩

end
end Theory.KitaevCut.WeakBond
