import ConeWeightsClasses

/-!
# Telescoping an integer matrix recurrence
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeWeights
open InverseCone KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ} {C : ℕ → Matrix ι ι ℝ} {d : ℕ → ℝ}

def num (C : ℕ → Matrix ι ι ℝ) (m : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range m, t^j • C j

def den (d : ℕ → ℝ) (m : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range m, t^(j+1) * d j

def Recurs (A : Matrix ι ι ℝ) (C : ℕ → Matrix ι ι ℝ) (d : ℕ → ℝ) (m : ℕ) : Prop :=
  C m = 0 ∧ A * C 0 = 0 ∧
    (∀ j < m, A * C (j+1) + C j = d j • 1) ∧
    (∀ j < m, 0 ≤ d j) ∧ (∃ j < m, 0 < d j)

omit [DecidableEq ι] in
theorem telescoping (C : ℕ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (t : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, t^(j+1) • (A * C (j+1))) + A * C 0 =
      A * num C m t + t^m • (A * C m) := by
  have e := Finset.sum_range_succ' (fun j => t^j • (A * C j)) m
  rw [Finset.sum_range_succ,pow_zero,one_smul] at e
  simp only [num,Matrix.mul_sum,Matrix.mul_smul]
  exact e.symm

theorem Recurs.identity (h : Recurs A C d m) (t : ℝ) :
    (A + t • (1 : Matrix ι ι ℝ)) * num C m t = den d m t • 1 := by
  obtain ⟨hm,h0,hr,_⟩ := h
  have e := telescoping C A t m
  rw [hm,h0,Matrix.mul_zero,smul_zero,add_zero,add_zero] at e
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,← e,num,Finset.smul_sum,den,
    Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_smul,mul_comm t,← pow_succ,← smul_add,hr j (Finset.mem_range.mp hj),smul_smul]

theorem Recurs.den_pos (h : Recurs A C d m) (ht : 0 < t) : 0 < den d m t := by
  obtain ⟨_,_,_,hw,i,hi,hp⟩ := h
  exact Finset.sum_pos' (fun j hj => mul_nonneg (pow_nonneg ht.le _) (hw j (Finset.mem_range.mp hj)))
    ⟨i,Finset.mem_range.mpr hi,mul_pos (pow_pos ht _) hp⟩

omit [DecidableEq ι] in
theorem num_nonneg {r v : ι → ℝ} (h : ∀ j < m, Dominates r (C j))
    (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) :
    0 ≤ ∑ i, r i * v i * (num C m t *ᵥ v) i := by
  simp only [num,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j hj => ?_
  have g := mul_nonneg (pow_nonneg ht j) ((h j (Finset.mem_range.mp hj)).nonneg hv)
  rw [Finset.mul_sum] at g
  simpa only [mul_left_comm] using g

end
end Theory.KitaevPauli.Ring.ConeWeights
