import GreenHalfForm

/-!
# A denominator and one weighted sum suffice for the threshold test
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

def compare (n k : ℕ) (D R : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * (count n+y)^2)^k * R y - count n^k * D y

structure Data (n k : ℕ) (D R : ℝ → ℝ) : Prop where
  positive : ∀ y : ℝ, 0 < y → 0 < D y
  formula : ∀ a ∈ Ioo (0:ℝ) (1/2), R (arg n a) = D (arg n a) * mass n k a
  change : Change (compare n k D R)

variable {D R : ℝ → ℝ}

theorem compare_eq (h : Data n k D R) (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    compare n k D R (arg n a) =
      count n^k * D (arg n a) * (score n k a-1) := by
  have he : 2 * (count n + arg n a)^2 = count n * (count n/(2 * a^2)) := by
    have h1 := ha.1
    rw [arg,Survival.parameter]
    field_simp
    ring
  rw [compare,h.formula _ ha,he,mul_pow,score]
  ring

theorem Data.transfer (h : Data n k D R) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (hs : 1 ≤ score n k a) : 1 ≤ score n k b := by
  have hy (x) (hx : x ∈ Ioo (0:ℝ) (1/2)) : 0 < arg n x :=
    mul_pos (count_pos n) (Survival.parameter_pos hx)
  have hm (x) (hx : x ∈ Ioo (0:ℝ) (1/2)) :
      0 < count n^k * D (arg n x) :=
    mul_pos (pow_pos (count_pos n) k) (h.positive _ (hy x hx))
  have hw := h.change.transfer (hy b hb)
    (mul_le_mul_of_nonneg_left (Survival.parameter_order ha hab) (count_pos n).le)
    (show 0 ≤ compare n k D R (arg n a) by
      rw [compare_eq h ha];exact mul_nonneg (hm _ ha).le (sub_nonneg.mpr hs))
  rw [compare_eq h hb] at hw
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hw (hm _ hb))

end
end Theory.KitaevPauli.Ring.GreenHalf
