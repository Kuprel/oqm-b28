import GreenStreamSeries

/-!
# An initial polynomial and inverse steps produce the desired scalar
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

variable {d : ℕ} {q : ℕ → ℝ} {w : ℕ → ℕ → ι → ℝ}

structure Stream (Z V : Matrix ι ι ℝ) (d k : ℕ) (q : ℕ → ℝ)
    (w : ℕ → ℕ → ι → ℝ) : Prop where
  nonneg : ∀ i ≤ d, 0 ≤ q i
  positive : 0 < q d
  initial : ∀ i ≤ d, w 0 i = q i • (1 : ι → ℝ)
  step : ∀ j < k, Step Z V d (w j) (w (j+1))

omit [DecidableEq ι] in
theorem Stream.pos (h : Stream Z V d k q w) {y : ℝ} (hy : 0 < y) :
    0 < Green.poly d q y := by
  apply Finset.sum_pos'
  · exact fun i hi => mul_nonneg
      (h.nonneg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (pow_pos hy _).le
  exact ⟨d,Finset.mem_range.mpr (Nat.lt_succ_self _),mul_pos h.positive (pow_pos hy _)⟩

omit [DecidableEq ι] in
theorem Stream.start (h : Stream Z V d k q w) (y : ℝ) :
    eval d (w 0) y = Green.poly d q y • (1 : ι → ℝ) := by
  rw [eval,Green.poly,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h.initial _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),smul_smul,mul_comm]

theorem lift (hr : Rows label Z V) (h : Stream Z V d k q w)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) {j : ℕ} (hj : j ≤ k) :
    mark label *ᵥ eval d (w j) (arg n a) =
      Green.poly d q (arg n a) • GreenHalf.image n j a := by
  induction j with
  | zero =>
    rw [h.start,mulVec_smul,GreenHalf.image,pow_zero,one_mulVec]
    congr 1
    funext x
    simp [mark,mulVec,dotProduct]
  | succ j ih =>
    apply mulVec_injective_iff_isUnit.mpr (GreenPower.unit ha n)
    rw [mulVec_smul,GreenHalf.image,pow_succ',mulVec_mulVec,
      mulVec_mulVec,← Matrix.mul_assoc,right ha,Matrix.one_mul]
    rw [system,hr.intertwine,← mulVec_mulVec,← arg,
      (h.step j hj).evaluate,ih (by omega)]
    rfl

def last (label : Survival.Config n → ι) (w : ℕ → ℕ → ι → ℝ) (k i : ℕ) :=
  ∑ x, w k i (label x)

theorem scalar (hr : Rows label Z V) (h : Stream Z V d k q w)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    Green.poly d (last label w k) (arg n a) = Green.poly d q (arg n a) * mass n k a := by
  have e := congrArg (fun v : Survival.Config n → ℝ => ∑ x, v x)
    (lift hr h ha (j := k) le_rfl)
  have e' : ∑ x, eval d (w k) (arg n a) (label x) =
      Green.poly d q (arg n a) * mass n k a := by
    simpa [mark,mulVec,dotProduct,mass,GreenHalf.image,Survival.total,ite_mul,Finset.mul_sum] using e
  rw [← e']
  simp only [Green.poly,last,eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end
end Theory.KitaevPauli.Ring.GreenStream
