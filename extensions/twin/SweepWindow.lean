import FieldRightWin
import Kitaev.Cut.Ramp

/-! An end contribution may be any fixed matrix bounded by the remaining energy
for every positive coupling. In particular we can average different choices. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

def EndBound (h : ℕ) (A : Mat) : Prop :=
  ∀ {e : ℝ}, 0 < e → ∀ {n lo : ℕ}, lo+h+2 ≤ n → ∀ φ : ℕ → ℝ,
    Q n lo (h+2) A φ + ∑ k ∈ range (lo+h+1), hh (1+e) n k φ ≤ En (1+e) n φ

theorem EndBound.mix {h : ℕ} {A B : Mat} (a : EndBound h A) (b : EndBound h B)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    EndBound h (fun x y => (1-t) * A x y + t * B x y) := by
  intro e he n lo hn φ
  rw [Q_add, Q_smul, Q_smul]
  linarith only [mul_le_mul_of_nonneg_left (a he hn φ) (sub_nonneg.mpr t1),
    mul_le_mul_of_nonneg_left (b he hn φ) t0]

namespace Field

theorem skew_extend (lo h : ℕ) {K : Mat} (s : Skew (2^h) K) : Skew (2^(lo+h)) (wide lo K) := by
  intro u hu w hw
  have f : ∀ z < 2^(lo+h), z/2^lo < 2^h := fun z hz => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]
    exact hz
  rw [wide, wide]
  by_cases c : u%2^lo = w%2^lo
  · rw [ite_eq_left c, ite_eq_left c.symm, s _ (f u hu) _ (f w hw)]
  · simp [c, Ne.symm c]

theorem jump_extend (lo h : ℕ) (K : Mat) :
    wide lo (jump (fun u => sgnb u h) K) = jump (fun u => sgnb u (lo+h)) (wide lo K) := by
  have e : ∀ x, sgnb (x / 2^lo) h = sgnb x (lo+h) := by
    intro x
    rw [sgnb,sgnb,← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  funext x y
  simp only [jump, wide, e]
  split <;> ring

def reward (h : ℕ) (K : Mat) : Mat :=
  fun x y => lin (h+1) (jump (fun u => sgnb u h) K) x y - sq (h+1) K x y

theorem skew_bound {h : ℕ} {K : Mat} (s : Skew (2^(h+1)) K) : EndBound h (reward h K) := by
  intro e he n lo hn φ
  have w := skew_extend lo (h+1) s
  rw [← Nat.add_assoc lo h 1] at w
  have r := skew_right he (show lo+h+1 < n by omega) w φ
  have q : lo+(h+1)+1 ≤ n := by omega
  unfold reward
  rw [Q_sub, Q_sq q, Q_lin q, jump_extend, ← Nat.add_assoc lo h 1, En,
    show n+1 = (lo+h+1)+(n-(lo+h)) by omega, sum_range_add _ (lo+h+1) (n-(lo+h))]
  have : ∑ k ∈ range (n-(lo+h)), hh (1+e) n (lo+h+(k+1)) φ =
      ∑ k ∈ range (n-(lo+h)), hh (1+e) n (lo+h+1+k) φ :=
    sum_congr rfl fun k _ => by rw [show lo+h+(k+1) = lo+h+1+k by omega]
  rw [this] at r
  linarith

end Field
end
end Theory.KitaevCut.Window
