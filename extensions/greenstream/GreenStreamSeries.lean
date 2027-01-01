import GreenHalfLimit

/-!
# Coefficient checks for one column of a quadratic pencil
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenStream
open UnsolvedTargets Single GreenRows GreenPower GreenHalf
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

variable {d : ℕ} {c u : ℕ → ι → ℝ}

def eval (d : ℕ) (c : ℕ → ι → ℝ) (y : ℝ) : ι → ℝ :=
  ∑ i ∈ Finset.range (d+1), y^i • c i

def delay (c : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | i+1 => c i

omit [Fintype ι] [DecidableEq ι] in
theorem delay_eval (hd : c d = 0) (y : ℝ) :
    eval d (delay c) y = y • eval d c y := by
  rw [eval,Finset.sum_range_succ',delay,smul_zero,add_zero,eval,
    Finset.sum_range_succ,hd,smul_zero,add_zero,Finset.smul_sum]
  simp only [delay,smul_smul,pow_succ']

structure Step (Z V : Matrix ι ι ℝ) (d : ℕ) (u c : ℕ → ι → ℝ) : Prop where
  high : c d = 0
  next : delay c d = 0
  eqn : ∀ i ≤ d, Z *ᵥ c i + V *ᵥ delay c i + delay (delay c) i = u i

theorem Step.evaluate (h : Step Z V d u c) (y : ℝ) :
    pencil Z V y *ᵥ eval d c y = eval d u y := by
  have he : Z *ᵥ eval d c y + V *ᵥ eval d (delay c) y + eval d (delay (delay c)) y =
      eval d u y := by
    simp only [eval,Matrix.mulVec_sum,mulVec_smul,← Finset.sum_add_distrib,← smul_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h.eqn i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [delay_eval h.next,delay_eval h.high,mulVec_smul,smul_smul,← sq] at he
  rw [pencil,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  exact he

end
end Theory.KitaevPauli.Ring.GreenStream
