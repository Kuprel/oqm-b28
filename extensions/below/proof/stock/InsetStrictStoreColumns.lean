import InsetStrictStoreMasks

/-!
# What the column checks certify
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Guard KitaevCheck Finset

structure Valid (d : Source) (n : ℕ) (c : Table) : Prop where
  cols : ∀ j < n, colTest d n c j = true
  vec : vectors d n c = true

structure Packed (n x : ℕ) (f : ℕ → ℤ) : Prop where
  size : x < place n
  test : ∀ i < n, matchesAt x i (f i) = true

variable {n x : ℕ} {f : ℕ → ℤ} {d : Source} {c : Table}

theorem small_eq {z : ℤ} (h : small z = true) : |z| ≤ 2^167 := by
  simp only [small,decide_eq_true_eq] at h
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

theorem Packed.expand (h : Packed n x f) : short n x = weigh n f := by
  rw [short,signed _ h.size]
  unfold weigh
  apply sum_congr rfl
  intro i hi
  have g := h.test i (mem_range.mp hi)
  simp only [matchesAt, Bool.and_eq_true,decide_eq_true_eq] at g
  exact congrArg _ (by exact_mod_cast g.1 : (lane x i:ℤ) - ((2^167:ℕ):ℤ) = f i)

theorem Packed.bound (h : Packed n x f) {i : ℕ} (hi : i < n) : |f i| ≤ 2^167 := by
  have g := h.test i hi
  simp only [matchesAt,Bool.and_eq_true] at g
  exact small_eq g.2

theorem Valid.columns (h : Valid d n c) {k : ℕ} (hk : k < n) :
    Packed n (c.L k) (fun j => L d j k) ∧ Packed n (c.K k) (fun j => K d j k) ∧
    Packed n (c.R k) (fun j => R d j k) ∧ Packed n (c.H k) (fun j => H d j k) ∧
    |delay d k| ≤ 2^167 := by
  have v := h.cols k hk
  simp only [colTest,Bool.and_eq_true,decide_eq_true_eq,every_eq] at v
  exact ⟨⟨v.1.1.1.1.1,fun i hi => (v.2 i hi).1.1.1⟩,
    ⟨v.1.1.1.1.2,fun i hi => (v.2 i hi).1.1.2⟩,
    ⟨v.1.1.1.2,fun i hi => (v.2 i hi).1.2⟩,⟨v.1.1.2,fun i hi => (v.2 i hi).2⟩,
    small_eq v.1.2⟩

theorem Valid.tails (h : Valid d n c) :
    Packed n c.y (cy d) ∧ Packed n c.x (cx d) ∧
    Packed (4*n+2) c.endVec (fun i => last d (addr n i)) := by
  have v := h.vec
  simp only [vectors,Bool.and_eq_true,decide_eq_true_eq,every_eq] at v
  exact ⟨⟨v.1.1.1.1.1.1,fun i hi => (v.1.2 i hi).1⟩,
    ⟨v.1.1.1.1.1.2,fun i hi => (v.1.2 i hi).2⟩,
    ⟨v.1.1.1.1.2,fun i hi => (v.2 i hi).1.1.1.1⟩⟩

theorem Valid.ends (h : Valid d n c) {i : ℕ} (hi : i < 4*n+2) :
    |front d (addr n i)| ≤ 2^167 ∧ |last d (addr n i)| ≤ 2^167 ∧
    (odd d.s (addr n i) = false → last d (addr n i) = 0) := by
  have v := h.vec
  simp only [vectors,Bool.and_eq_true,decide_eq_true_eq,every_eq,Bool.or_eq_true] at v
  have g := (v.2 i hi).1.1
  exact ⟨small_eq g.1.2,h.tails.2.2.bound hi,fun ht => g.2.resolve_left (by simp [ht])⟩

theorem Valid.mask (h : Valid d n c) {i : ℕ} (hi : i < 4*n+2) :
    Mask (4*n+2) (select c (odd d.s (addr n i))) i := by
  have v := h.vec
  simp only [vectors,Bool.and_eq_true,decide_eq_true_eq,every_eq] at v
  cases ht : odd d.s (addr n i)
  · refine ⟨v.1.1.1.2,?_,?_⟩
    · intro j hj
      change lane c.evenMask j ≤ 1
      rw [(v.2 j hj).1.2]
      split <;> decide
    · change lane c.evenMask i = 1
      simp [(v.2 i hi).1.2,ht]
  · refine ⟨v.1.1.2,?_,?_⟩
    · intro j hj
      change lane c.oddMask j ≤ 1
      rw [(v.2 j hj).2]
      split <;> decide
    · change lane c.oddMask i = 1
      simp [(v.2 i hi).2,ht]

end Theory.KitaevCut.Inset.Machine.StrictStorage
