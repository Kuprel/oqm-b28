import CutBitsOrder

/-!
# Integral inputs for the three-vector test
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {v w y z : Cube n → ℤ}

abbrev den : ℤ := 2^96
abbrev cap : ℤ := 2^112

structure Sizes (n : ℕ) (p h a : ℤ) : Prop where
  count : n ≤ 30
  numerator : 0 < h
  low : h ≤ p
  high : p+h ≤ den
  margin : 0 < a
  max : a ≤ cap

def limit (n : ℕ) (h : ℤ) : ℤ := 18*(n+1:ℤ)^2*h*den*cap

structure Cert (p h a : ℤ) (w y z : Cube n → ℤ) : Prop extends Sizes n p h a where
  anchor : 0 < w (vac n)
  fixed : z (vac n) = 0
  box : ∀ i, 0 ≤ z i ∧ z i ≤ w i ∧ w i ≤ cap
  room : ∀ i, (n+1:ℤ)*z i < a
  slope0 : ∀ i, a ≤ mix 1 0 w i + mix 0 1 y i
  slope1 : ∀ i, a ≤ mix 1 0 w i + mix 1 1 y i
  error : ∀ i, |mix p den w i| < h*a
  gap : ∀ i, i ≠ vac n → limit n h < mix p den (mix p den z) i

theorem cast_slope (b : ℤ) (w y : Cube n → ℤ) (x : Cube n) :
    ((mix 1 0 w x + mix b 1 y x : ℤ) : ℝ) = slope b (vec w) (vec y) x := by
  unfold Barrier.slope
  rw [Int.cast_add,cast_mix,cast_mix,Int.cast_one,Int.cast_zero,
    scaled,scaled,affine (b:ℝ) 0,sub_zero,add_mulVec,smul_mulVec]
  simp [add_comm]

theorem Cert.check (hc : Cert p h a w y z) :
    Check p h den cap a (vec w) (vec y) (vec z) := by
  refine ⟨by norm_num [den],by exact_mod_cast hc.numerator,by exact_mod_cast hc.low,
    by exact_mod_cast hc.high,by exact_mod_cast hc.margin,by exact_mod_cast hc.max,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold PackedCut.vec;exact_mod_cast hc.anchor
  · unfold PackedCut.vec;exact_mod_cast hc.fixed
  · intro i;unfold PackedCut.vec;exact_mod_cast hc.box i
  · intro i;unfold PackedCut.vec;exact_mod_cast hc.room i
  · intro i
    have e := Int.cast_le (R := ℝ) |>.mpr (hc.slope0 i)
    rwa [cast_slope,Int.cast_zero] at e
  · intro i
    have e := Int.cast_le (R := ℝ) |>.mpr (hc.slope1 i)
    rwa [cast_slope,Int.cast_one] at e
  · intro i
    rw [← cast_mix]
    exact_mod_cast hc.error i
  · intro i hi
    have e := Int.cast_lt (R := ℝ) |>.mpr (hc.gap i hi)
    rw [cast_mix,show vec (mix p den z) = scaled p den (vec z) from funext (cast_mix _ _ _)] at e
    have eu : (↑(limit n h) : ℝ) = 18*(n+1:ℝ)^2*(h:ℝ)*den*cap := by
      unfold limit;push_cast;rfl
    rw [eu] at e
    exact e


end
end Theory.KitaevCut.CutBits
