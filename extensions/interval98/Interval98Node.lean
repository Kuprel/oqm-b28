import Interval98Range
import FrontNode
import GateRaw
import CreditTouch
import LiftRange
import RawWide

/-! Numerical parameters of a certificate for squared count changes. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Interval98
open Cert Window Finset

variable {e : ℝ}

def Extra (e : ℝ) (he : 0 < e) : Prop :=
  ∀ {s B M : ℕ}, 5 ≤ s → s+871*B+16 = M → ∀ {b : ℕ}, b < B →
    (chain (1+e) (by linarith) M).Paid (fun (i : Fin 800) x => emp (s+871*b+i) 12 x) (Dual.debit e s b M)
      (fun x => 800*((nuq₁:ℝ) + (dnu₁ - refund e)*blkD s B b x) + cQ₁) CQ

def NodeG (z : Lift.NumN) : Prop :=
  Nonempty (GateCert 3 1 4 67 9 12 2 (z.e:ℝ) gCQ z.n z.m z.c0 z.c1 z.c2)

theorem NodeG.of {r : RawN} (G : r.GateGood) (h : r.K = 67) (hC : (r.C:ℚ)/2^44 = gCQ) : NodeG r.liftNum := by
  have e1 : ((r.liftNum.e : ℚ):ℝ) = r.ε := by simp only [RawN.liftNum, RawN.ε]; push_cast; rfl
  have e2 : ((r.liftNum.n : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e3 : ((r.liftNum.m : ℚ):ℝ) = r.dν/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e4 : ((r.liftNum.c0 : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e5 : ((r.liftNum.c1 : ℚ):ℝ) = r.c1/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e6 : ((r.liftNum.c2 : ℚ):ℝ) = r.c2/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e7 : ((gCQ : ℚ):ℝ) = r.C/2^44 := by rw [← hC]; push_cast; rfl
  rw [NodeG, e1, e2, e3, e4, e5, e6, e7]
  rw [← h]
  exact ⟨(RawN.gate G).cert⟩

end Theory.KitaevCut.Count.Interval98
