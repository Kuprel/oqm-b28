import EndpointTest

/-!
# Normalized differences and return counts

The denominator for the free counts is the number of paths with no marks.
For the losses, it is the number of ordinary paths starting at a single site.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def R (n k j : ℕ) : ℝ := excess n k j / allC n k 0
def D (n k j : ℕ) : ℝ := cost n k j / allC n (k+1) 0

theorem D_nonneg (n k j : ℕ) : 0 ≤ D n k j :=
  div_nonneg (cost_nonneg ..) (base_pos ..).le

theorem D_ratio (n k j : ℕ) : D n k j = (ret n k j:ℝ) / sites n ^ (k+1) := by
  rw [D,cost,allC,ordinary,sites,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by positivity)

theorem D_init (n : ℕ) : D n 0 0 = 1 := by
  rw [D_ratio,ret_empty,pow_one,sites,div_self (by positivity)]

theorem R_empty (n j : ℕ) (h : k < j) : R n k j = 0 := by
  rw [R,past_end n h,zero_div]

theorem R_one (n k : ℕ) : R n (k+1) 1 = R n k 1 + 2*D n k 0 := by
  have ha := base_pos n k
  have hb := sites_pos n
  unfold R D
  rw [excess_one,base_step]
  field_simp

theorem R_two (n k : ℕ) : R n (k+1) 2 =
    R n k 2 + 2*R n k 1 + 3*D n k 1 - 2*(k:ℝ)*D n k 0 := by
  have ha := base_pos n k
  have hb := sites_pos n
  unfold R D
  rw [excess_two,base_step]
  field_simp

theorem R_step (n k j : ℕ) : R n (k+1) (j+2) =
    R n k (j+2) + 2*R n k (j+1) + R n k j + ((j:ℝ)+3)*D n k (j+1) -
    (2*(k:ℝ)-j)*D n k j := by
  have ha := base_pos n k
  have hb := sites_pos n
  unfold R D excess
  rw [higher_step n k j,higher_step n k (j+1),base_step]
  push_cast
  field_simp
  ring

theorem R_one_min (n k : ℕ) : 2 ≤ R n (k+1) 1 := by
  rw [R,le_div_iff₀ (base_pos ..)]
  exact first_bound n k

theorem R_two_min (n k : ℕ) : 4*(k:ℝ) ≤ R n (k+1) 2 := by
  rw [R,le_div_iff₀ (base_pos ..)]
  exact second_bound n k


end
end Theory.KitaevPauli.Ring.Forward
