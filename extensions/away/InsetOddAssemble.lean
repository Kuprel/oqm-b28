import InsetOddSynth

/-!
# Local states follow the certified maps
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Matrix Galerkin Transfer
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (a : Basis I) (Y : Matrix I I ℝ)
  (v : Series) {n : ℕ}

def packet (w : Word) : Local I → ℝ :=
  Sum.elim (Sum.elim (fun _ => v w) (fun x => listen a v x.2 (x.1::w)))
    (fun i => send a Y v i w)

theorem ceiling :
    first Y *ᵥ (fun i => listen a v i []) = sample a Y v [] := by
  funext x
  rcases x with i|i <;>
    simp [first,sample,send_empty,mulVec,dotProduct,Matrix.one_apply]

theorem packed (c : Bool) (w : Word) :
    kid a Y c *ᵥ packet a Y v w = sample a Y v (c::w) := by
  funext x
  rcases x with i|i <;> cases c <;>
    simp [mulVec,dotProduct,packet,kid,Fintype.sum_sum_type,Fintype.sum_prod_type,feed,
      sample,send_next,Matrix.one_apply]

variable {v}

theorem unpacked (hv : Stops n v) (w : Word) :
    parent a *ᵥ packet a Y v w = sample a Y v w := by
  funext x
  rcases x with i|i
  · rw [show sample a Y v w (.inl i) = _ from listen_node hv a i w]
    simp [parent,mulVec,dotProduct,packet,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Basis.ports,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      Sum.elim_inl,Sum.elim_inr,of_apply,Matrix.zero_apply]
  · simp [parent,mulVec,dotProduct,packet,Fintype.sum_sum_type,sample,Matrix.one_apply]

variable {a Y} {P : Matrix (State I) (State I) ℝ}

theorem Controls.base (g : Controls a Y P) (h : a.Valid) (hv : Stops n v) (h0 : v [] = 0) :
    0 ≤ form P (sample a Y v []) := by
  have H := g.boundary (fun i => listen a v i [])
  simpa [ceiling,listen_read hv h,h0] using H

theorem Controls.local_bound (g : Controls a Y P) (hv : Stops n v) (w : Word) :
    form P (sample a Y v w) + v w ^ 2 / 16 ≤
      value a P (sample a Y v (false::w)) + value a P (sample a Y v (true::w)) := by
  have H := g.node (packet a Y v w)
  rw [unpacked a Y hv,packed,packed] at H
  exact H

end
end Theory.KitaevCut.Inset.Machine.Odd
