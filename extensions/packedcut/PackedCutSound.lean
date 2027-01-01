import PackedCutTest

/-!
# From the packed equality to both polynomial identities
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

variable {w : Cube n → ℕ} {p q : ℕ}

theorem checked_witness (hs : 0 < s) (hb : 2*2^r < 2^s)
    (hp : small s r (m+1) p = true) (hw : ∀ x, small s r m (w x) = true)
    (hbs : (7*n+5)*2^r < 2^s)
    (he : ∀ x, act (2^s) n (bias s r m w) x =
      (if isVac n x then signed s r (m+1) p else 0)) :
    Witness m (delta n) (realCol (rows s r m w)) (fun i => ↑(digit s r p i)) := by
  refine certify (rows s r m w) (digit s r p) (B := 2^s) (u := 2^r)
    (by positivity) (by positivity) (by exact_mod_cast hbs) (rows_top _ _ _ _)
    (rows_le hb hw) (fun _ hi => digit_le hb hp hi) ?_
  intro x
  push_cast
  rw [rows_curve hs hb hw,poly,← signed_sum hs hb hp]
  have eu := cast_act ((2:ℤ)^s) n (bias s r m w) x
  push_cast at eu
  rw [← eu,he,delta]
  simp only [isVac_true]
  split <;> simp

theorem checked_sum (hs : 0 < s) (hb : 2*2^r < 2^s)
    (hq : small s r (m+1) q = true) (hw : ∀ x, small s r m (w x) = true)
    (hbs : (2^n+1)*2^r < 2^s)
    (he : sigma n (bias s r m w) = signed s r (m+1) q) (i : ℕ) (hi : i ≤ m) :
    total (realCol (rows s r m w)) i = ↑(digit s r q i) := by
  let v := rows s r m w
  let c (j : ℕ) := sigma n (v j) - digit s r q j
  have hc (j : ℕ) (hj : j < m+1) : |c j| < (2:ℤ)^s := by
    have hh : ((2:ℤ)^n+1)*2^r < 2^s := by exact_mod_cast hbs
    rw [add_mul,one_mul] at hh
    exact ((abs_sub _ _).trans (add_le_add (sigma_le _ _ (rows_le hb hw j))
      (digit_le hb hq hj))).trans_lt hh
  have e : ∑ j ∈ Finset.range (m+1), ((2:ℝ)^s)^j * (c j:ℝ) = 0 := by
    simp only [c,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
    rw [← signed_sum hs hb hq,← he,sum_range_succ,sub_eq_zero]
    have hz : sigma n (v m) = 0 := by
      rw [sigma_sum]
      simp [v,rows_top]
    rw [hz,Int.cast_zero,mul_zero,add_zero]
    have e := rows_curve hs hb hw
    have h := congrArg (fun z : Column n => ∑ x, z x) e
    simp only [curve,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [Finset.sum_comm] at h
    simp only [sigma_sum,Int.cast_sum,Finset.mul_sum]
    exact h
  have h := residual_real (show (0:ℤ) < 2^s by positivity) (m+1) c hc
    (by push_cast; exact e) i (by omega)
  change sigma n (v i) - digit s r q i = 0 at h
  rw [sub_eq_zero,sigma_sum] at h
  have g := congrArg (fun a : ℤ => (a:ℝ)) h
  simp only [Int.cast_sum] at g
  exact g

end
end Theory.KitaevCut.PackedCut
