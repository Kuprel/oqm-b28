import RenewalLocal

/-!
# Removing the first or last k letters

Read a matched word from the appropriate end. The sum over its two
possible first bits gives a two-dimensional Cauchy inequality at
each depth. The same bound holds at either end.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin
noncomputable section

def takeBit : Bool → Bool → Series → Series
  | false => tailAt
  | true => fromRight

def remove (side : Bool) : ℕ → Series → Series → Series
  | 0,f,u => f [] • u
  | k+1,f,u => remove side k (tailAt false f) (takeBit side false u) +
    remove side k (tailAt true f) (takeBit side true u)

theorem take_linear (d i : Bool) (u v : Series) (a : ℝ) :
    takeBit d i (u-a • v) = takeBit d i u-a • takeBit d i v := by
  cases d <;> rfl

theorem take_mass (d : Bool) (n : ℕ) (u : Series) :
    mass (n+1) u = mass n (takeBit d false u) + mass n (takeBit d true u) := by
  cases d
  · exact mass_succ n u
  · exact mass_last n u

theorem remove_linear (d : Bool) (k : ℕ) (f u v : Series) (a : ℝ) :
    remove d k f (u-a • v) = remove d k f u-a • remove d k f v := by
  induction k generalizing f u v with
  | zero => simp only [remove]; module
  | succ k ih => simp only [remove,take_linear,ih]; module

theorem two_sq (a b c d : ℝ) : (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  linarith [sq_nonneg (a*d-b*c)]

theorem remove_size (d : Bool) (k : ℕ) (f u : Series) (n : ℕ) :
    size n (remove d k f u) ≤ size k f * size (n+k) u := by
  induction k generalizing f u with
  | zero => simp [remove,size_smul]
  | succ k ih =>
    rw [remove]
    apply le_trans (size_add ..)
    apply le_trans (add_le_add (ih (tailAt false f) (takeBit d false u))
      (ih (tailAt true f) (takeBit d true u)))
    apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg ..) (size_nonneg ..))
    apply le_trans (two_sq _ _ _ _)
    rw [mul_pow]
    simp only [size_sq,Nat.add_succ]
    rw [← mass_succ,← take_mass]

theorem remove_coeff (d : Bool) (k : ℕ) (f u : Series) (w : Word) :
    |remove d k f u w| ≤ size k f * size (w.length+k) u :=
  (coeff_bound _ _).trans (remove_size _ _ _ _ _)

end
end Theory.KitaevCut.Renewal.Transfer
