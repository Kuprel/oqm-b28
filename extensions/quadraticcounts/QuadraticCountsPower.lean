import TiltedReturnsResult

/-! Powers of the product of two binomial rows. -/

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

def pairRow : Two := (1+X)*(1+C X)
def twin (k i j : ℕ) := (k.choose i:ℝ)*k.choose j
def volume (n k : ℕ) := (2:ℝ)^(n+2)*(n+3:ℝ)^k
def loss (n k i j : ℕ) := (cell (lossPoly n k) i j:ℝ) / volume n k
def mainTerm (n k i j : ℕ) := twin (k-1) i j * totalMass n k

theorem volume_pos (n k : ℕ) : 0 < volume n k := by unfold volume;positivity

theorem pair_eval (a b : ℝ) : plug a b pairRow = scaleAt a b := by
  simp only [pairRow,map_mul,map_add,map_one,plug_X,plug_CX,scaleAt]

theorem pair_constant (k : ℕ) : cell (pairRow^k) 0 0 = 1 := by
  have he : (cell (pairRow^k) 0 0:ℝ) = 1 := by
    rw [← zero_eval,map_pow,pair_eval,scaleAt]
    simp
  exact_mod_cast he

theorem pair_cell (k i j : ℕ) : (cell (pairRow^k) i j:ℝ) = twin k i j := by
  have he : pairRow^k = (1+X)^k * C ((1+X)^k) := by
    have hp (f g : Two) : (f*g)^k = f^k*g^k := mul_pow f g k
    rw [pairRow,hp,C_pow,C_add,C_1]
  rw [he,cell,coeff_mul_C,coeff_one_add_X_pow,coeff_natCast_mul,coeff_one_add_X_pow]
  simp [twin]

theorem row_factor (n : ℕ) : Duo.row n = ((n+3:ℕ):Two)*pairRow := by
  rw [Duo.row,pairRow,mul_assoc]

theorem cell_sum (f : ℕ → Two) (k i j : ℕ) :
    cell (∑ m ∈ Finset.range k, f m) i j = ∑ m ∈ Finset.range k, cell (f m) i j := by
  induction k with
  | zero => simp [cell]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← ih]
    simp [cell]

theorem loss_expansion (n k : ℕ) :
    lossPoly n k = ∑ m ∈ Finset.range k, Duo.row n ^ (k-1-m)*(((2^(n+2):ℕ):Two)*ends n m) := by
  induction k with
  | zero => simp [lossPoly]
  | succ k ih =>
    rw [lossPoly,ih,Finset.mul_sum,Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← mul_assoc,← pow_succ',show k-1-m+1 = k-m by have := Finset.mem_range.mp hm;omega]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
