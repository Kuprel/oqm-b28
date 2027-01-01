import GreenHalfScalar

/-!
# Pairing columns at depths floor and ceiling of half the exponent
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenHalf
open UnsolvedTargets Single GreenRows GreenPower
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

variable {p : ℝ → ℝ} {v : ℝ → ℕ → ι → ℝ}

def numerator (label : Survival.Config n → ι) (v : ℝ → ℕ → ι → ℝ) (m k : ℕ) (y : ℝ) :=
  ∑ x, v y m (label x) * v y k (label x)

theorem columns (hi : Inputs label Z V k p v) (hm : m ≤ k)
    (hc : Change (compare n (m+k) (fun y => p y^(m+k)) (numerator label v m k))) :
    Data n (m+k) (fun y => p y^(m+k)) (numerator label v m k) := by
  refine ⟨fun y hy => pow_pos (hi.positive y hy) _,?_,hc⟩
  intro a ha
  exact half_total hi.rows ha (hi.solves _ (mul_pos (count_pos n)
    (Survival.parameter_pos ha))) hm

theorem halves (hi : Inputs label Z V ((k+1)/2) p v)
    (hc : Change (compare n k (fun y => p y^k)
      (numerator label v (k/2) ((k+1)/2)))) :
    Data n k (fun y => p y^k) (numerator label v (k/2) ((k+1)/2)) := by
  have e : k/2 + (k+1)/2 = k := by omega
  refine ⟨fun y hy => pow_pos (hi.positive y hy) _,?_,hc⟩
  intro a ha
  have h := half_total hi.rows ha (hi.solves _ (mul_pos (count_pos n)
    (Survival.parameter_pos ha))) (show k/2 ≤ (k+1)/2 by omega)
  rw [e] at h
  exact h

theorem even_formula (hi : Inputs label Z V k p v)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    ∑ x, (v (arg n a) k (label x))^2 = p (arg n a)^(2*k) * mass n (2*k) a := by
  simp only [sq,two_mul]
  exact half_total hi.rows ha (hi.solves _ (mul_pos (count_pos n)
    (Survival.parameter_pos ha))) le_rfl

end
end Theory.KitaevPauli.Ring.GreenHalf
