import TiltedReturnsFlow

/-! Row bounds, positivity and identification with the walk of the balance identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem mark_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : Positive (mark a b n) := by
  intro u v
  rw [mark,of_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  unfold gain stay
  split_ifs <;> positivity

theorem walk_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : Positive (walk a b n) := by
  intro u v
  exact add_nonneg (pos_mat le_rfl n u v) (mark_nonneg ha hb n u v)

theorem mark_rows (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : rows (mark a b n) (2*(a+b)) := by
  intro u
  have h := mark_action a b 1 u
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one] at h
  rw [h,inv_mul_le_iff₀ (by positivity)]
  have ht := Finset.sum_le_card_nsmul Finset.univ
    (fun j => stay a b u j + gain a b u j) (2*(a+b)) (by
      intro j _
      unfold stay gain
      split_ifs <;> linarith)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  push_cast at ht
  exact ht

theorem mark_cols (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : rows (mark a b n)ᵀ (2*(a+b)) := by
  rw [reverse_mark,add_comm a]
  exact mark_rows hb ha n

theorem walk_action (a b : ℝ) (x : Config n → ℝ) :
    walk a b n *ᵥ x = (n+3:ℝ)⁻¹ • forward a b x := by
  funext u
  rw [walk,add_mulVec,Pi.add_apply,mark_action,mat,smul_mulVec,Pi.smul_apply,
    Pi.smul_apply,forward,Pi.add_apply,Pi.smul_apply]
  simp only [smul_eq_mul,kernel_row,current,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold idle Survival.jump gain stay z
  split_ifs <;> ring

theorem walk_power (a b : ℝ) (x : Config n → ℝ) (k : ℕ) :
    (walk a b n)^k *ᵥ x = ((n+3:ℝ)⁻¹)^k • Duo.iterate a b x k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul,one_mulVec,Duo.iterate]
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,walk_action,smul_smul,pow_succ,Duo.iterate]

theorem returns_eq (a b : ℝ) (n k : ℕ) :
    singles n ⬝ᵥ (walk a b n)^k *ᵥ singles n =
      plug b a (ends n k)/(n+3:ℝ)^k := by
  rw [ends_plug,pinned,against,walk_power]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul,inv_pow]

end
end Theory.KitaevPauli.Ring.TiltedReturns
