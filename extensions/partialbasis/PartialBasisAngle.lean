import PartialBasisMatrix

/-! The same two by two rotation acts on every pair in the partial transform. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PartialBasis
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

abbrev Label (m n : ℕ) := Cube m × Cube n

def entryAt (m n : ℕ) (v : V (n+1+m)) (z : Label m n) (i : Bool) :=
    (changeAt m n 0 *ᵥ v) (pack n m (z.1,i,z.2))

def clause (m n : ℕ) (u : V (n+1+m)) (s : ℝ) : Prop :=
  ∀ z, 0 ≤ (changeAt m n s *ᵥ u) z

theorem pivot_at (s : ℝ) (i : Bool) :
    pivot s false i = pivot 0 false i - s * pivot 0 true i ∧
    pivot s true i = pivot 0 true i + s * pivot 0 false i := by
  cases i <;> constructor <;> norm_num [pivot,X,Z]
  ring

theorem rotate (m n : ℕ) (u : V (n+1+m)) (z : Label m n) (s : ℝ) :
    (changeAt m n s *ᵥ u) (pack n m (z.1,false,z.2)) =
      entryAt m n u z false - s * entryAt m n u z true ∧
    (changeAt m n s *ᵥ u) (pack n m (z.1,true,z.2)) =
      entryAt m n u z true + s * entryAt m n u z false := by
  simp only [entryAt,changeAt,mulVec,dotProduct,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro j _
  · obtain ⟨⟨l,i,r⟩,rfl⟩ := (pack n m).surjective j
    rw [box_at,box_at,box_at,(pivot_at s i).1]
    ring
  · obtain ⟨⟨l,i,r⟩,rfl⟩ := (pack n m).surjective j
    rw [box_at,box_at,box_at,(pivot_at s i).2]
    ring

theorem criterion (m n : ℕ) (u : V (n+1+m)) (s : ℝ) :
    clause m n u s ↔ ∀ z,
      0 ≤ entryAt m n u z false - s * entryAt m n u z true ∧
      0 ≤ entryAt m n u z true + s * entryAt m n u z false := by
  constructor
  · intro h z
    rw [← (rotate m n u z s).1,← (rotate m n u z s).2]
    exact ⟨h _,h _⟩
  · intro h j
    obtain ⟨⟨l,i,r⟩,rfl⟩ := (pack n m).surjective j
    have e := h (l,r)
    rw [← (rotate m n u (l,r) s).1,← (rotate m n u (l,r) s).2] at e
    cases i
    · exact e.1
    · exact e.2

end
end Theory.KitaevCut.PartialBasis
