import SweepRaw
import SweepPad
import FrontNode

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Lift
open Cert Window

def EndNode (n : NumW) : Prop := ∃ C : EndRamp 5 64 5 600 200 (n.e:ℝ) n.E n.d n.c (fun s => (n.dr s:ℝ)), Nonempty (EndHard C n.q)

def _root_.Theory.KitaevCut.Cert.RawSweep.liftNum (r : RawSweep) : NumW :=
  ⟨(r.u:ℚ)/(4*r.q), r.E/2^44, r.d0/2^44, r.c/2^44, r.c'/2^44, fun s => r.dr s/2^44⟩

theorem EndNode.skew {r : RawSweep} (G : r.Good) (h : r.K ≤ 64) : EndNode r.liftNum := by
  have e1 : ((r.liftNum.e : ℚ):ℝ) = r.ε := by simp only [RawSweep.liftNum, RawSweep.ε]; push_cast; rfl
  have e2 : ((r.liftNum.E : ℚ):ℝ) = r.E/2^44 := by simp only [RawSweep.liftNum]; push_cast; rfl
  have e3 : ((r.liftNum.d : ℚ):ℝ) = r.d0/2^44 := by simp only [RawSweep.liftNum]; push_cast; rfl
  have e4 : ((r.liftNum.c : ℚ):ℝ) = r.c/2^44 := by simp only [RawSweep.liftNum]; push_cast; rfl
  have e5 : ((r.liftNum.q : ℚ):ℝ) = r.c'/2^44 := by simp only [RawSweep.liftNum]; push_cast; rfl
  have e6 : (fun s => ((r.liftNum.dr s : ℚ):ℝ)) = fun s => (r.dr s:ℝ)/2^44 := by funext s; simp only [RawSweep.liftNum]; push_cast; rfl
  rw [EndNode, e1, e2, e3, e4, e5, e6]
  exact ⟨(RawSweep.small G).ramp.pad G.K5 h, ⟨(RawSweep.small G).hardC.pad G.K5 h⟩⟩

end Theory.KitaevCut.Count.Lift
