import TailNegativeBeam

/-!
# Interval summation for a collection of coordinates
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

def score (t : ℝ) (u : Cube n → ℝ) (i : ℕ) (x : Cube n) : ℝ :=
  1000 * u x * (front t n i *ᵥ u) x + u x * u x

def bound (B : Box) (U : Cube n → Box) (i : ℕ) (x : Cube n) : ℤ :=
  1000*(times (U x) (beam B n i U x)).2 + den*(times (U x) (U x)).2

theorem term_bound {B : Box} (ht : Holds B (den*t)) (hi : i < n)
    {u : Cube n → ℝ} {U : Cube n → Box} (hu : ∀ x, Holds (U x) (u x)) (x : Cube n) :
    den * score t u i x ≤ bound B U i x := by
  have a := ((hu x).times (beam_bound ht hi hu x)).2
  have b := ((hu x).times (hu x)).2
  rw [bound,score,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_mul]
  have hd : (0:ℝ) ≤ den := by norm_num [den]
  convert add_le_add (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 1000 by norm_num))
    (mul_le_mul_of_nonneg_left b hd) using 1
  ring

noncomputable def collect : ∀ k, (Cube k → ℤ) → ℤ
  | 0, f => f ()
  | k+1, f => collect k (f ∘ Sum.inl) + collect k (f ∘ Sum.inr)

theorem collect_eq (k : ℕ) (f : Cube k → ℤ) : collect k f = ∑ x, f x := by
  induction k with
  | zero =>
    change Unit → ℤ at f
    change f () = ∑ x : Unit, f x
    simp
  | succ k ih =>
    rw [collect,ih,ih]
    change Cube k ⊕ Cube k → ℤ at f
    change _ = ∑ x : Cube k ⊕ Cube k, f x
    exact (Fintype.sum_sum_type f).symm

def test (B : Box) (U : Cube n → Box) (i : ℕ) (f : Cube k → Cube n) : ℤ :=
  collect k (bound B U i ∘ f)

theorem sum_bound {B : Box} (ht : Holds B (den*t)) (hi : i < n)
    {u : Cube n → ℝ} {U : Cube n → Box} (hu : ∀ x, Holds (U x) (u x))
    (f : Cube k → Cube n) :
    den * ∑ j, score t u i (f j) ≤ test B U i f := by
  rw [test,collect_eq,Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => term_bound ht hi hu (f j))

theorem scale (u : Cube n → ℝ) (i : ℕ) (x : Cube n) :
    score t (r • u) i x = r^2 * score t u i x := by
  simp only [score,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem negative {B : Box} (ht : Holds B (den*t)) (hi : i < n)
    {u : Cube n → ℝ} {U : Cube n → Box} (hu : ∀ x, Holds (U x) ((r • u) x))
    (f : Cube k → Cube n) (hn : test B U i f < 0) :
    1000 * ∑ j, u (f j) * (front t n i *ᵥ u) (f j) < -∑ j, u (f j)^2 := by
  have h := (sum_bound ht hi hu f).trans_lt (show (test B U i f:ℝ) < 0 by exact_mod_cast hn)
  simp only [scale,← Finset.mul_sum] at h
  have h1 : ∑ j, score t u i (f j) < 0 := by
    by_contra! hn'
    have hd : (0:ℝ) ≤ den := by norm_num [den]
    exact (not_le_of_gt h) (mul_nonneg hd (mul_nonneg (sq_nonneg _) hn'))
  simp only [score,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h1
  simp only [sq]
  linarith only [h1]

end
end Theory.KitaevCut.TailNegative
