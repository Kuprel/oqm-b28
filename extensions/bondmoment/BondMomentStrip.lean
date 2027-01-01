import BondMomentPair

/-!
# All the bond terms use one fixed endpoint comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.BondMoment
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem succ_link (t : ℝ) (hn : i < n) (u : V (n+1)) :
    link t u (i+1) = link t (lo u) i - link t (hi u) i := by
  have hA : T n * spin n (i+1) + spin n (i+1) * T n = 0 := by
    cases n with
    | zero => omega
    | succ n => exact OneField.orthogonal n i
  unfold link slope
  rw [split,hA,smul_zero,add_zero]
  let A := D t n * spin n (i+1) + spin n (i+1) * D t n
  change Cube n ⊕ Cube n → ℝ at u
  change (fromBlocks (spin n i) 0 0 (-spin n i) *ᵥ u) ⬝ᵥ (fromBlocks A 0 0 A *ᵥ u) -
    2*t * (u ⬝ᵥ (fromBlocks (spin n i) 0 0 (-spin n i) *ᵥ u)) = _
  rw [fromBlocks_mulVec,fromBlocks_mulVec,dot_sum,dot_sum u]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,neg_mulVec,
    neg_dotProduct,dotProduct_neg]
  unfold lo hi A
  ring!

noncomputable def bond : (n : ℕ) → V n → ℕ → ℝ
  | 0, _, _ => 0
  | n+1, u, 0 => lo u ⬝ᵥ ((1-J n) *ᵥ hi u)
  | n+1, u, i+1 => bond n (lo u) i - bond n (hi u) i

theorem local_link (ht : 0 < t) (hi : i < n) (u : V n) :
    link t u i = 4 * bond n u i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [first_link ht,bond]
    | succ i =>
      have h : i < n := by omega
      rw [succ_link t h,ih h,ih h,bond,mul_sub]

theorem tip (u : V (n+1)) : bond (n+1) u n = 0 := by
  induction n with
  | zero => simp [bond,J]
  | succ n ih => rw [bond,ih,ih,sub_self]

theorem difference (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0) (hi : i < n) :
    t * (slope u (i+1) - slope u i) =
      2 * (bond n u i - bond n u (n-1-i)) := by
  have h := step ht hu hi
  rw [local_link ht hi,local_link ht (i := n-1-i) (by omega)] at h
  linarith

end
end Theory.KitaevCut.BondMoment
