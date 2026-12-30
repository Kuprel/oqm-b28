import InsetStrictStoreRound

/-!
# The three products with the odd transition
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Matrix Guard Finset
noncomputable section

structure Ready (d : Source) (n : ℕ) : Prop where
  checks : ∀ i < n, auxTest d n i = true

variable {d : Source} {n : ℕ}

theorem Ready.aux (h : Ready d n) (i : Fin n) :
    u d i = total (fun k => change d i k * b d k) n ∧
    v d i = total (fun k => change d i k * q d k) n ∧
    w d i = total (fun k => p d k * change d k i) n ∧
    (d.s.odd i = true → p d i = 0 ∧ q d i = 0) ∧
    (d.s.odd i = false → u d i = 0) := by
  have g := h.checks _ i.isLt
  simp only [auxTest,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at g
  exact ⟨g.1.1.1.1,g.1.1.1.2,g.1.1.2,
    fun ht => g.1.2.resolve_left (by simp [ht]),fun ht => g.2.resolve_left (by simp [ht])⟩

theorem twice_total (n : ℕ) (f g : ℕ → ℤ) :
    twice (total (fun i => f i * g i) n) = ∑ i : Fin n, full (f i) * full (g i) := by
  rw [twice,total_eq,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,full,full]
  ring

theorem Ready.u (h : Ready d n) (i : Fin n) :
    (trial d n).u i = ∑ j : Fin n, d.s.trans n true i j * d.s.v n j := by
  change twice (StrictStorage.u d i) = _
  rw [(h.aux i).1,twice_total n (change d i) (b d)]
  apply sum_congr rfl
  intro j _
  rw [change_eq d i j,← trial_b d j]
  rfl

theorem Ready.v (h : Ready d n) (i : Fin n) :
    (trial d n).v i = ∑ j : Fin n, d.s.trans n true i j * (trial d n).q j := by
  change twice (StrictStorage.v d i) = _
  rw [(h.aux i).2.1,twice_total n (change d i) (q d)]
  apply sum_congr rfl
  intro j _
  rw [change_eq d i j]
  rfl

theorem Ready.w (h : Ready d n) (i : Fin n) :
    (trial d n).w i = ∑ j : Fin n, (trial d n).p j * d.s.trans n true j i := by
  change twice (StrictStorage.w d i) = _
  rw [(h.aux i).2.2.1,twice_total n (p d) (fun k => change d k i)]
  apply sum_congr rfl
  intro j _
  rw [change_eq d j i]
  rfl

theorem Ready.odd (h : Ready d n) {i : Fin n} (hi : d.s.odd i = true) :
    (trial d n).p i = 0 ∧ (trial d n).q i = 0 ∧
    (trial d n).a i = 0 ∧ (trial d n).b i = 0 := by
  have h₀ := (h.aux i).2.2.2.1 hi
  simp [trial,full,h₀,a,b,Dyadic.Data.selected,hi]

theorem Ready.even (h : Ready d n) {i : Fin n} (hi : d.s.odd i = false) :
    (trial d n).u i = 0 := by
  simp [trial,twice,(h.aux i).2.2.2.2 hi]

theorem Ready.mixed (h : Ready d n) {i j : Fin n} (he : d.s.odd i ≠ d.s.odd j) :
    (trial d n).b i * (trial d n).p j - (trial d n).q i * (trial d n).a j = 0 := by
  cases hi : d.s.odd i
  · have hj : d.s.odd j = true := by cases hj : d.s.odd j <;> simp_all
    simp [(h.odd hj).1,(h.odd hj).2.2.1]
  · simp [(h.odd hi).2.2.2,(h.odd hi).2.1]

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
