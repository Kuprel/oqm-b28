import RenewalEstimates

/-!
# Finite sets of words and their lengths

The Hilbert ball defined using lengths is equivalently tested on
arbitrary finite sets of words. The latter description is convenient
for norms of two factors obtained by cutting at a separator.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset
noncomputable section

namespace Lengths

theorem word_injective (n : ℕ) : Function.Injective (word n) := by
  induction n with
  | zero =>
    intro v w _
    cases v; cases w; rfl
  | succ n ih =>
    intro v w he
    cases v <;> cases w <;> simp [word, ih.eq_iff] at he <;> rw [he]

def encode : (w : Word) → Cube w.length
  | [] => ()
  | false :: w => Sum.inl (encode w)
  | true :: w => Sum.inr (encode w)

theorem decode (w : Word) : word w.length (encode w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [encode, word, ih]

def level (n : ℕ) : Finset Word := univ.image (word n)

@[simp] theorem mem_level {n : ℕ} {w : Word} : w ∈ level n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact word_length _ _
  · rintro rfl
    exact mem_image.mpr ⟨encode w, mem_univ _, decode w⟩

def levels (S : Finset ℕ) := S.biUnion level

@[simp] theorem mem_levels {S : Finset ℕ} {w : Word} : w ∈ levels S ↔ w.length ∈ S := by
  simp [levels]

def point (r : ℝ) (f : Series) (w : Word) : ℝ := (r^w.length * f w)^2

theorem point_nonneg (r : ℝ) (f : Series) (w : Word) : 0 ≤ point r f w := sq_nonneg _

theorem level_sum (r : ℝ) (f : Series) (n : ℕ) :
    ∑ w ∈ level n, point r f w = (r^n * size n f)^2 := by
  rw [level, sum_image (word_injective n).injOn, mul_pow, size_sq, mass, Finset.mul_sum]
  simp [point, layer, mul_pow]

theorem levels_disjoint (S : Finset ℕ) : (↑S : Set ℕ).PairwiseDisjoint level := by
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun w hw hv => h ((mem_level.mp hw).symm.trans (mem_level.mp hv))

theorem levels_sum (r : ℝ) (f : Series) (S : Finset ℕ) :
    ∑ w ∈ levels S, point r f w = ∑ n ∈ S, (r^n * size n f)^2 := by
  rw [levels, sum_biUnion (levels_disjoint S)]
  exact sum_congr rfl (fun n _ => level_sum _ _ _)

end Lengths

open Lengths

variable {r M : ℝ} {f g : Series}

theorem AtMost.words (h : AtMost r M f) (W : Finset Word) : ∑ w ∈ W, point r f w ≤ M^2 := by
  apply le_trans _ (h.bound (W.image List.length))
  rw [← levels_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun w hw => mem_levels.mpr (mem_image_of_mem _ hw)) (fun w _ _ => point_nonneg _ _ w)

theorem AtMost.of_words (hm : 0 ≤ M)
    (h : ∀ W : Finset Word, ∑ w ∈ W, point r f w ≤ M^2) : AtMost r M f := by
  refine ⟨hm, fun S => ?_⟩
  rw [← levels_sum]
  exact h _

def reflected (f : Series) : Series := fun w => f w.reverse

@[simp] theorem reflected_twice (f : Series) : reflected (reflected f) = f := by
  funext w
  simp [reflected]

theorem AtMost.reflected (h : AtMost r M f) : AtMost r M (reflected f) := by
  apply AtMost.of_words h.nonneg
  intro W
  have hb := h.words (W.image List.reverse)
  rw [sum_image List.reverse_injective.injOn] at hb
  simpa only [Lengths.point, List.length_reverse, Renewal.reflected] using hb

theorem sign_reverse (w : Word) : sign w.reverse = sign w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [List.reverse_cons, sign_append, ih, sign]

theorem grade_reflected (f : Series) : grade (reflected f) = reflected (grade f) := by
  funext w
  simp [reflected, grade, sign_reverse]

end
end Theory.KitaevCut.Renewal
