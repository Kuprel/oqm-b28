import QuadraticCountsPower

/-! Each term has the same normalization per step and per starting singleton. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def slice (n k m i j : ℕ) :=
  (cell (pairRow^(k-1-m)*ends n m) i j:ℝ)/(n+3:ℝ)^(m+1)

theorem cell_scalar (p : Two) (c i j : ℕ) : cell ((c:Two)*p) i j = c*cell p i j := by
  rw [cell,coeff_natCast_mul,coeff_natCast_mul,cell,Nat.cast_id]

theorem slice_eq (n i j : ℕ) (hm : m < k) :
    (cell (Duo.row n^(k-1-m)*(((2^(n+2):ℕ):Two)*ends n m)) i j:ℝ) / volume n k =
    slice n k m i j := by
  have he : Duo.row n^(k-1-m)*(((2^(n+2):ℕ):Two)*ends n m) =
      (((n+3)^(k-1-m)*2^(n+2):ℕ):Two)*(pairRow^(k-1-m)*ends n m) := by
    have hp (f g : Two) : (f*g)^(k-1-m) = f^(k-1-m)*g^(k-1-m) := mul_pow f g _
    rw [row_factor,hp]
    simp only [Nat.cast_mul,Nat.cast_pow]
    ring
  rw [he,cell_scalar,volume,slice]
  push_cast
  have ht : (n+3:ℝ)^k = (n+3:ℝ)^(k-1-m)*(n+3:ℝ)^(m+1) := by
    rw [← pow_add,show k-1-m+(m+1) = k by omega]
  rw [ht]
  field_simp

theorem loss_eq (n k i j : ℕ) :
    loss n k i j = ∑ m ∈ Finset.range k, slice n k m i j := by
  rw [loss,loss_expansion,cell_sum,Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ hm => slice_eq n i j (Finset.mem_range.mp hm)

theorem delta_eq (n k i j : ℕ) :
    loss n k i j - mainTerm n k i j =
      ∑ m ∈ Finset.range k, (slice n k m i j - twin (k-1) i j * retMass 0 n m) := by
  rw [loss_eq,mainTerm,totalMass,Finset.mul_sum,Finset.sum_sub_distrib]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
