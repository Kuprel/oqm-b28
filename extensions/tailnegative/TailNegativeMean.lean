import TailNegativeBeam
import RiseBitsApprox

/-!
# Combining the unrestricted averages on the two branches
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}
open ReflectCut CutDot RiseBits
variable {W Z : Cube c → ℕ} {s b : ℤ} {A B H J : Box}

def mean (t : ℝ) (u : Cube n → ℝ) (i : ℕ) := u ⬝ᵥ (front t n i *ᵥ u)

theorem separate (u v : Cube (n+1) → ℝ) :
    u ⬝ᵥ v = (lo u ⬝ᵥ lo v) + (hi u ⬝ᵥ hi v) :=
  Fintype.sum_sum_type (fun x => u x * v x)

theorem first_field (u : Cube n → ℝ) :
    BondMoment.slope u 0 = u ⬝ᵥ (T n *ᵥ u) := by
  rw [BondMoment.slope,OneField.first]

theorem start (t : ℝ) (u : Cube n → ℝ) : mean t u 0 = t*BondMoment.slope u 0 := by
  rw [mean,front_start,smul_mulVec,dotProduct_smul,smul_eq_mul,first_field]

theorem split (t : ℝ) (u : Cube (n+1) → ℝ) (i : ℕ) :
    mean t u (i+1) = t*BondMoment.slope u 0 + mean t (lo u) i -
      mean t (hi u) i - 2*BondMoment.slope (hi u) 0 := by
  have a : lo (front t (n+1) (i+1) *ᵥ u) = t • hi u + front t n i *ᵥ lo u :=
    funext (left u)
  have b : hi (front t (n+1) (i+1) *ᵥ u) =
      t • lo u - front t n i *ᵥ hi u - (2:ℝ) • (T n *ᵥ hi u) := by
    funext x
    have e := right (t := t) (i := i) u x
    change _ = t*lo u x - (front t n i *ᵥ hi u) x - 2 * (T n *ᵥ hi u) x
    rw [flipHead_mul]
    exact e
  rw [mean,separate,a,b,first_field,separate u (T (n+1) *ᵥ u),Tlo,Thi,first_field,
    mean,mean,dotProduct_add,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_smul]
  simp only [smul_eq_mul]
  ring

def pad (s : ℤ) : Box := (s-2,s+3)

theorem padding (hx : ((s:ℝ)-2)*2^204 ≤ x ∧ x < ((s:ℝ)+3)*2^204) :
    Holds (pad s) (x/2^204) := by
  simp only [Holds,pad,Int.cast_sub,Int.cast_add,Int.cast_ofNat]
  rw [le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
  exact ⟨hx.1,hx.2.le⟩

theorem factor (ht : Holds B (den*t)) {u : Cube n → ℝ}
    (hy : Holds (pad s) (BondMoment.slope u 0 / 2^204)) :
    Holds (times B (pad s)) (den * (t*BondMoment.slope u 0) / 2^204) := by
  convert ht.times hy using 1
  ring

def delta (B : Box) (s b : ℤ) (H J : Box) :=
  minus (minus (plus (times B (pad s)) H) J) (times (2*den,2*den) (pad b))

theorem branch {u : Cube (n+1) → ℝ} (ht : Holds B (den*t))
    (hx : Holds (pad s) (BondMoment.slope u 0 / 2^204))
    (hy : Holds (pad b) (BondMoment.slope (hi u) 0 / 2^204))
    (hl : Holds H (den * mean t (lo u) i / 2^204))
    (hr : Holds J (den * mean t (hi u) i / 2^204)) :
    Holds (delta B s b H J) (den * mean t u (i+1) / 2^204) := by
  have he : Holds (2*den,2*den) (2*(den:ℝ)) := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using Holds.point (2*den)
  rw [split,delta]
  convert (((factor ht hx).plus hl).minus hr).minus (he.times hy) using 1
  ring

end
end Theory.KitaevCut.TailNegative
