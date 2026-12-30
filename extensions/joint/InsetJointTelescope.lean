import InsetJointCharge

/-!
# Summing a storage difference over all words up to a fixed length
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

theorem next (Z : Series) (h : ∀ w, initial w = 0 → Z w = 0) (n : ℕ) :
    ∑ w ∈ level (n+1), Z w = ∑ w ∈ level n, Z (false::w) := by
  rw [Inset.Storage.sum_level,Inset.Storage.sum_level (fun w => Z (false::w))]
  change (∑ v : Cube n ⊕ Cube n, Z (word (n+1) v)) = _
  rw [Fintype.sum_sum_type]
  simp only [word,fun w => h (true :: w) rfl,sum_const_zero,add_zero]

def short (n : ℕ) := levels (range n)

theorem telescope (Z : Series) (h : ∀ w, initial w = 0 → Z w = 0) (n : ℕ) :
    ∑ w ∈ short n, (Z (false::w)-Z w) = ∑ w ∈ level n, Z w := by
  rw [short,levels,sum_biUnion (levels_disjoint _)]
  induction n with
  | zero =>
    rw [sum_range_zero,Inset.Storage.sum_level]
    simp only [word,h [] rfl,sum_const_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_sub_distrib,next Z h n]
    abel

def FiniteAt (f : Series) (N : ℕ) := ∀ w : Word, N ≤ w.length → f w = 0

variable {s t e C : ℝ} {f g : Series} {K : Field} {u v : Word} {m N : ℕ}

theorem FiniteAt.clear (hf : FiniteAt f N) (hu : N < u.length) : leftRun f u = 0 := by
  unfold leftRun run front
  refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
  intro k
  apply hf
  simp
  omega

theorem FiniteAt.empty (hg : FiniteAt g N) (hv : N < v.length) : previous t g v = 0 := by
  cases v with
  | nil => simp [previous,sample,x]
  | cons c v =>
    rw [List.length_cons] at hv
    cases c
    · rw [prior_next,sample,hg v (by omega)]
      ring
    · exact prior_zero _ _ rfl

theorem Storage.clearLeft (h : Storage K e C) (hf : FiniteAt f N) (hm : N < m)
    (s t : ℝ) (g : Series) (v : Word) :
    ∑ u ∈ short m, (firstValue K s t f g (false::u) v - firstValue K s t f g u v) = 0 := by
  have h0 (u : Word) (hu : initial u = 0) : firstValue K s t f g u v = 0 := by
    simp [firstValue,hu,h.first]
  rw [telescope (fun u => firstValue K s t f g u v) h0]
  apply sum_eq_zero
  intro u hu
  simp [firstValue,sample,hf.clear (by rwa [mem_level.mp hu] : N < u.length)]

theorem Storage.clearRight (h : Storage K e C) (hg : FiniteAt g N) (hm : N < m)
    (s t : ℝ) (f : Series) (u : Word) :
    ∑ v ∈ short m, (lastValue K s t f g u (false::v) - lastValue K s t f g u v) = 0 := by
  have h0 (v : Word) (hv : initial v = 0) : lastValue K s t f g u v = 0 := by
    simp [lastValue,hv,h.second,Form.eval]
  rw [telescope (lastValue K s t f g u) h0]
  apply sum_eq_zero
  intro v hv
  have h1 : N < v.length := by rwa [mem_level.mp hv]
  simp [lastValue,hg.empty h1,sample,hg.clear h1,Form.zero]

end
end Theory.KitaevCut.Inset.Joint
