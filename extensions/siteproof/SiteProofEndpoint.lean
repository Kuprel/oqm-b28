import SiteProofLower

/-!
# The two integer endpoint tests imply the real inequality on the whole interval
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.SiteProof
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open PackedCut CutBits Barrier
variable {P H M : ℤ} {w y z f : Cube n → ℤ} {u : Cube n → ℝ}

def score (i : ℕ) (P : ℤ) (w z f : Cube n → ℤ) (x : Cube n) : ℤ :=
    mix P den f x + den * lower n i (w-z) (w+z) x

structure Rows (i : ℕ) (P H : ℤ) (w z f : Cube n → ℤ) : Prop where
  sign : ∀ x, 0 ≤ lower n i f f x
  low : ∀ x, 0 < score i (P-H) w z f x
  high : ∀ x, 0 < score i (P+H) w z f x

theorem at_end (h : ∀ j, |(u - vec w) j| ≤ vec z j) {x : Cube n}
    (hh : 0 < score i P w z f x) :
    0 < ((raise n i)ᵀ *ᵥ u + D ((P:ℝ)/den) n *ᵥ vec f) x := by
  have hd : (0:ℝ) < den := by norm_num [den]
  have hb (j : Cube n) : ((w-z) j : ℝ) ≤ u j ∧ u j ≤ ((w+z) j : ℝ) := by
    have e := abs_le.mp (h j)
    simp only [Pi.sub_apply,Pi.add_apply,PackedCut.vec,Int.cast_sub,Int.cast_add] at e ⊢
    constructor <;> linarith
  have e := (Int.cast_pos (R := ℝ)).mpr hh
  rw [score,Int.cast_add,cast_mix,scaled_eq hd,Pi.smul_apply,smul_eq_mul,Int.cast_mul] at e
  have hb' := mul_le_mul_of_nonneg_left (bound (i := i) hb x).1 hd.le
  apply pos_of_mul_pos_right _ hd.le
  rw [Pi.add_apply,mul_add]
  rw [add_comm] at e
  exact e.trans_le (add_le_add_left hb' _)

theorem between {l r : ℝ} (h : t ∈ Icc l r) {x : Cube n}
    (v b : Cube n → ℝ)
    (hl : 0 < (b + D l n *ᵥ v) x) (hr : 0 < (b + D r n *ᵥ v) x) :
    0 < (b + D t n *ᵥ v) x := by
  by_cases hs : 0 ≤ (direction n *ᵥ v) x
  · rw [affine t l,add_mulVec,smul_mulVec,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [Pi.add_apply] at hl
    linarith only [hl,mul_nonneg (sub_nonneg.mpr h.1) hs]
  · rw [affine t r,add_mulVec,smul_mulVec,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [Pi.add_apply] at hr
    linarith only [hr,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.2) (le_of_not_ge hs)]

end
end Theory.KitaevCut.SiteProof
