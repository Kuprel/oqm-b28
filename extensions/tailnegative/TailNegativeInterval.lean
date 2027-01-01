import CutBlocksRoot

/-!
# Integer intervals for conditional averages
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

abbrev Box := ℤ × ℤ

def Holds (A : Box) (x : ℝ) := (A.1:ℝ) ≤ x ∧ x ≤ (A.2:ℝ)

def plus (A B : Box) : Box := (A.1+B.1,A.2+B.2)
def minus (A B : Box) : Box := (A.1-B.2,A.2-B.1)
def times (A B : Box) : Box :=
  (min (min (A.1*B.1) (A.2*B.1)) (min (A.1*B.2) (A.2*B.2)),
   max (max (A.1*B.1) (A.2*B.1)) (max (A.1*B.2) (A.2*B.2)))

variable {A B : Box}

theorem Holds.point (a : ℤ) : Holds (a,a) a := ⟨le_rfl,le_rfl⟩

theorem Holds.plus (hx : Holds A x) (hy : Holds B y) : Holds (plus A B) (x+y) := by
  simp only [Holds,TailNegative.plus,Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Holds.minus (hx : Holds A x) (hy : Holds B y) : Holds (minus A B) (x-y) := by
  simp only [Holds,TailNegative.minus,Int.cast_sub]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem Holds.right (hx : Holds A x) (y : ℝ) :
    min ((A.1:ℝ)*y) ((A.2:ℝ)*y) ≤ x*y ∧ x*y ≤ max ((A.1:ℝ)*y) ((A.2:ℝ)*y) := by
  rcases le_total 0 y with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 h),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 h),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 h)⟩

theorem Holds.times (hx : Holds A x) (hy : Holds B y) : Holds (times A B) (x*y) := by
  have h := hy.right x
  simp only [mul_comm _ x] at h
  simp only [Holds,TailNegative.times,Int.cast_min,Int.cast_max,Int.cast_mul]
  exact ⟨(min_le_min (hx.right _).1 (hx.right _).1).trans h.1,
    h.2.trans (max_le_max (hx.right _).2 (hx.right _).2)⟩

end
end Theory.KitaevCut.TailNegative
