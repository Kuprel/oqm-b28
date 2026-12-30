import RenewalChargeForm

/-!
# Square-root growth and exact commutation of the charge

The bound is uniform from zero through one in the charge parameter.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Finset
noncomputable section

variable {r e t b : ℝ} {u v : Series} {n j : ℕ}

theorem flip_mass_le (he : e ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 2)
    (n : ℕ) (u : Series) : mass n (flipCharge e t u) ≤ (16*n)*mass n u := by
  induction n generalizing t u with
  | zero => simp [mass_zero, flip_zero]
  | succ n ih =>
    have ha : 0 ≤ e+t := add_nonneg he.1 ht.1
    have hb : e+t ≤ 3 := by linarith [he.2,ht.2]
    have hc : (e+t)^2+2*(e+t) ≤ 16 := by nlinarith
    have hq := mul_le_mul_of_nonneg_right hc (mass_nonneg (n+1) u)
    have hv := mul_le_mul_of_nonneg_left (dot_toggle n (tailAt false u) (tailAt true u)) ha
    rw [flip_mass, mass_succ]
    rw [mass_succ] at hq
    push_cast
    linarith [ih (t := 0) (by norm_num) (tailAt false u),
      ih (t := 2) (by norm_num) (tailAt true u),
      mass_nonneg n (tailAt false u),mass_nonneg n (tailAt true u)]

theorem plus_short (he : e ∈ Set.Icc (0:ℝ) 1) (hs : Short j u) (hb : AtMost r b u) :
    AtMost r (4 * J j * b) (plus e u) := by
  have hp := J_pos j
  have hx := hb.nonneg
  refine ⟨by positivity,fun S => ?_⟩
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.bound S) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [mul_pow, mul_pow (r^n) (size n u), size_sq, size_sq, mul_left_comm ((4*J j)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (flip_mass_le he (by norm_num : (2:ℝ) ∈ Set.Icc (0:ℝ) 2) n u)
  by_cases hn : depth j ≤ n
  · have h : layer n u = 0 := by
      funext w
      exact hs _ (by rw [word_length]; exact hn)
    simp [mass,h]
  · apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
    have h : (n:ℝ) ≤ J j^2 := by
      unfold J
      exact_mod_cast (le_of_not_ge hn : n ≤ depth j)
    linarith

theorem toggle_depends (h : ∀ w : Word, w.length = n → u w = v w) {w : Word}
    (hw : w.length = n) : toggle u w = toggle v w := by
  cases w with
  | nil => rfl
  | cons i w => exact h _ hw

theorem charge_depends (e : ℝ) (h : ∀ w : Word, w.length = n → u w = v w)
    {w : Word} (hw : w.length = n) : charge e u w = charge e v w := by
  induction n generalizing u v w with
  | zero => simp only [List.length_eq_zero_iff] at hw; subst w; rfl
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons i w =>
      have hw' : w.length = n := by simpa using hw
      have H (a : Bool) : ∀ p : Word, p.length = n → tailAt a u p = tailAt a v p :=
        fun p hp => h (a :: p) (by simp [hp])
      cases i
      · rw [charge, charge, ih (H false) hw', h (true :: w) hw]
      · rw [charge, charge, ih (H true) hw', h (false :: w) hw, toggle_depends (H true) hw']

theorem plus_trim (e : ℝ) (j : ℕ) (u : Series) : plus e (trim j u) = trim j (plus e u) := by
  funext w
  have he : ∀ x : Word, x.length = w.length →
      trim j u x = (ramp j w.length • u) x := by
    intro x hx
    simp [trim,hx]
  unfold plus
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [charge_depends e he (w := w) rfl, toggle_depends he (w := w) rfl,
    charge_smul, toggle_smul]
  simp only [Pi.smul_apply, smul_eq_mul, trim, Pi.add_apply]
  ring

end
end Theory.KitaevCut.Renewal.Galerkin
