import QuadraticCountsExpand

/-! Compare each coefficient by allowing two different nonnegative remainder polynomials. -/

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

theorem cell_add (p q : Two) (i j : ℕ) : cell (p+q) i j = cell p i j + cell q i j := by
  simp only [cell,coeff_add]

theorem separate (p q f : Two) (hq : cell q 0 0 = 1) :
    p*f + (cell f 0 0:Two)*(p*rest q) = (cell f 0 0:Two)*(p*q) + p*rest f := by
  have hh := TiltedReturns.split q
  rw [hq,Nat.cast_one] at hh
  calc
    _ = p*(rest f+(cell f 0 0:Two)) + (cell f 0 0:Two)*(p*rest q) := by
      rw [TiltedReturns.split]
    _ = (cell f 0 0:Two)*(p*(rest q+1)) + p*rest f := by ring
    _ = _ := by rw [hh]

theorem compare_cell (p q f : Two) (hq : cell q 0 0 = 1) (i j : ℕ) :
    (cell (p*f) i j:ℝ)-cell f 0 0*(cell (p*q) i j:ℝ) =
    (cell (p*rest f) i j:ℝ)-cell f 0 0*(cell (p*rest q) i j:ℝ) := by
  have he := congrArg (fun z => cell z i j) (separate p q f hq)
  simp only [cell_add,cell_scalar] at he
  have h := congrArg (fun z : ℕ => (z:ℝ)) he
  push_cast at h
  linarith

theorem weigh_cell (ha : 0 ≤ a) (hb : 0 ≤ b) (p q f : Two) (hq : cell q 0 0 = 1) (i j : ℕ) :
    |(cell (p*f) i j:ℝ)-cell f 0 0*(cell (p*q) i j:ℝ)| * (a^i*b^j) ≤
    plug a b p*(plug a b (rest f) + cell f 0 0*plug a b (rest q)) := by
  rw [compare_cell p q f hq]
  have he := extract ha hb (p*rest f) i j
  have hh := mul_le_mul_of_nonneg_left (extract ha hb (p*rest q) i j)
    (Nat.cast_nonneg (α:=ℝ) (cell f 0 0))
  rw [map_mul] at he hh
  have h1 : 0 ≤ (cell (p*rest f) i j:ℝ)*(a^i*b^j) := by positivity
  have h2 : 0 ≤ (cell f 0 0:ℝ)*(cell (p*rest q) i j:ℝ)*(a^i*b^j) := by positivity
  rw [← abs_of_nonneg (show 0 ≤ a^i*b^j by positivity),← abs_mul,sub_mul]
  exact abs_sub_le_iff.mpr ⟨by linarith only [he,hh,h1,h2],by linarith only [he,hh,h1,h2]⟩

end
end Theory.KitaevPauli.Ring.QuadraticCounts
