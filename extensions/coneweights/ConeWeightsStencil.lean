import ConeWeightsFlip

/-!
# An entry test using only two flips and prefix signs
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

variable {label : Bits (n+3) → ι}

def raw (label : Bits (n+3) → ι) (v : ι → ℝ) (x : Bits (n+3)) : ℝ :=
  if negative x then v (label x) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem raw_eq (label : Bits (n+3) → ι) (v : ι → ℝ) :
    signedLift (raw label v) = lift label v := by
  funext x
  by_cases hx : negative x
  · simp only [signedLift,raw,lift,ite_eq_left hx]
  simp [signedLift,raw,lift,hx]

def entry (label : Bits (n+3) → ι) (x : Bits (n+3)) (k : ι) : ℝ :=
  ∑ j, ∑ i : Fin (n+3), if flip j x i = 0 then
    if label (flip (i+1) (flip j x)) = k then pref x j * pref (flip j x) (i+1)
    else 0 else 0

theorem row_eq (label : Bits (n+3) → ι) (v : ι → ℝ) (x : Bits (n+3)) :
    stencil (raw label v) x =
      if negative x then ∑ k, entry label x k * v k else 0 := by
  have eq (i j : Fin (n+3)) : negative (flip (i+1) (flip j x)) ↔ negative x := by
    simp [negative,parity_flip]
  by_cases hx : negative x
  · rw [ite_eq_left hx]
    simp only [entry,Finset.sum_mul,stencil,halfStep,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun k : ι => _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm (f := fun k : ι => _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : flip j x i = 0
    · simp [h,raw,eq,hx,ite_mul,mul_assoc]
    simp [h]
  simp [hx,stencil,halfStep,raw,eq]

theorem represents_of_rows (h : ∀ x, negative x → ∀ k, A (label x) k = entry label x k) :
    Represents label A := by
  intro v
  have e : stencil (raw label v) = raw label (A *ᵥ v) := by
    funext x
    rw [row_eq,raw]
    split_ifs with hx
    · change _ = ∑ k, A (label x) k * v k
      exact Finset.sum_congr rfl fun k _ => by rw [h x hx k]
    rfl
  have f := stencil_eq (raw label v)
  rw [e,raw_eq,raw_eq] at f
  rw [← f,mulVec_mulVec (M := bsum _) (N := bsum _),bsum_sq,smul_mulVec,one_mulVec]
  simp

/-- A single size can be certified by a label table, a matrix of flip
counts, a recurrence and weighted row inequalities. -/
theorem valid_of_tables (hL : Covers label)
    (hA : ∀ x, negative x → ∀ k, A (label x) k = entry label x k)
    (hr : Recurs A C d m) (hc : ∀ j < m, Dominates (mass label) (C j)) :
    Valid n :=
  ⟨ι,inferInstance,inferInstance,label,A,C,d,m,hL,represents_of_rows hA,hr,hc⟩


end
end Theory.KitaevPauli.Ring.ConeWeights
