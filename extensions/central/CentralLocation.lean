import CentralPeak
import CentralCut

/-!
# Locating a large contribution among the extra-move counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem off_small (hx : x ∈ Ioo (0:ℝ) 1) (hi : i ≤ steps n)
    (h : (1/8:ℝ)^(n+3) ≤ piece n i x)
    (hl : (i:ℝ) ≤ (2*(steps n:ℝ)+1)*x) :
    offset i (steps n) x ^ 2 ≤ 6*((n+3:ℕ):ℝ)*((2*(steps n:ℝ)+1)*x) := by
  let k := steps n
  let p := (i:ℝ)/((k:ℝ)+i)
  let B := (2*(k:ℝ)+1)*x
  let a := 1/(2*B)
  have hk : 0 < k := by unfold k steps; positivity
  have hx0 := hx.1
  have hp : p ∈ Ico (0:ℝ) 1 := ⟨by unfold p; positivity,
    (div_lt_one (by positivity : 0 < (k:ℝ)+i)).mpr (by linarith [show (0:ℝ) < k by positivity])⟩
  have hB : 0 < B := by unfold B; positivity
  have ha : 0 < a := by unfold a; positivity
  have hm : ((k:ℝ)+i)*p = i := mul_div_cancel₀ _ (by positivity)
  have he : 2*a*B = 1 := by unfold a; field_simp
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  have h1 : 2*a*((k:ℝ)+i)*x ≤ 1 := by
    rw [mul_assoc (2*a)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show (k:ℝ)+i ≤ 2*k+1 by linarith) hx.1.le)
      (by positivity : 0 ≤ 2*a)).trans he.le
  have h2 : 2*a*i ≤ 1 := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*a)).trans he.le
  have hb := peak_near (Ioo_subset_Icc_self hx) (Ico_subset_Icc_self hp) hm ha.le h1 h2
  have hd := piece_barrier (Ioo_subset_Ico_self hx) hp hi h hb
  change 1 / (2*B) * offset i k x ^ 2 < _ at hd
  rw [one_div,inv_mul_lt_iff₀ (by positivity)] at hd
  change offset i k x ^ 2 ≤ 6*((n+3:ℕ):ℝ)*B
  linarith only [hd]

end
end Theory.KitaevPauli.Ring.Central
