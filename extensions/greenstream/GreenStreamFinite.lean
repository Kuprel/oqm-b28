import GreenStreamCoefficients

/-!
# A finite set of signs suffices for each ring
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

variable {d : ℕ} {q r : ℕ → ℝ} {w : ℕ → ℕ → ι → ℝ}

def Signs (n k d : ℕ) (q r : ℕ → ℝ) : Prop :=
  ∃ b ≤ d+2*k, (∀ l < b, 0 ≤ coef n k d q r l) ∧
    ∀ l ≤ d+2*k, b < l → coef n k d q r l ≤ 0

theorem Signs.change (h : Signs n k d q r) :
    Change (GreenHalf.compare n k (Green.poly d q) (Green.poly d r)) := by
  obtain ⟨b,hb,hl,hr⟩ := h
  refine ⟨d+2*k,b,fun i => if i ≤ d+2*k then coef n k d q r i else 0,?_,?_,?_⟩
  · intro x _
    rw [coefficients,Green.poly,Green.poly]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  · intro i hi
    dsimp only
    rw [ite_eq_left (hi.le.trans hb)]
    exact hl _ hi
  intro i hi
  dsimp only
  split
  · exact hr i (by assumption) hi
  exact le_rfl

theorem valid_of_finite (hr : Rows label Z V) (h : Stream Z V d k q w)
    (hc : Signs n k d q (last label w k)) : Valid n k :=
  ⟨ι,inferInstance,inferInstance,label,Z,V,d,q,w,hr,h,hc.change⟩

theorem finite_transfer (hr : Rows label Z V) (h : Stream Z V d k q w)
    (hc : Signs n k d q (last label w k))
    (ha : a ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (hs : 1 ≤ score n k a) : 1 ≤ score n k b :=
  (valid_of_finite hr h hc).success.transfer ha hb hab hs

end
end Theory.KitaevPauli.Ring.GreenStream
