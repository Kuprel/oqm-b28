import InsetOddListen

/-!
# The second recurrence and the multiplier output

Each response is driven by the measured coefficient at its own node
and by the transpose transition applied to its parent's response.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Matrix Galerkin Transfer
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (a : Basis I) (Y : Matrix I I ℝ)
  (v : Series)

def send (i : I) : Series :=
  ∑ k : I × I, Y k.2 k.1 •
    (a.response true k.1 i ⋆ᵣ listen a v k.2)

def result : Series :=
  ∑ k : I × I, Y k.2 k.1 •
    (a.col true k.1 ⋆ᵣ listen a v k.2)

def sample (w : Word) : State I → ℝ :=
  Sum.elim (fun i => listen a v i w) (fun i => send a Y v i w)

theorem send_empty (i : I) :
    send a Y v i [] = ∑ j, Y j i * listen a v j [] := by
  simp [send,Fintype.sum_prod_type,Basis.start,Matrix.one_apply]

theorem driven (i j : I) (c : Bool) (w : Word) (p : Series) :
    (a.response true j i ⋆ᵣ p) (c::w) =
    (1 : Matrix I I ℝ) j i * p (c::w) + ∑ k, a.trans c k i *
      (a.response true j k ⋆ᵣ p) w := by
  change tailAt c (a.response true j i ⋆ᵣ p) w = _
  rw [tailAt_mul,Basis.start,Basis.bit_left]
  change ((1 : Matrix I I ℝ) j i * p (c::w)) + joinRight p (Ends.build (a.response true j) ((a.trans c)ᵀ i)) w = _
  simp only [Ends.build,map_sum,map_smul,transpose_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  rfl

theorem send_next (i : I) (c : Bool) (w : Word) :
    send a Y v i (c::w) =
      (∑ j, Y j i * listen a v j (c::w)) + ∑ k, a.trans c k i * send a Y v k w := by
  simp only [send,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,driven,_root_.mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp [Fintype.sum_prod_type,Matrix.one_apply]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem observed (w : Word) : readout a (sample a Y v w) = result a Y v w := by
  have e (i : I) (p : Series) : (a.col true i ⋆ᵣ p) w =
      ∑ j, a.initial j () * (a.response true i j ⋆ᵣ p) w := by
    change joinRight p (a.col true i) w = _
    rw [Basis.from_seed]
    simp only [Ends.build,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  simp only [readout,sample,Sum.elim_inr,send,result,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,e,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {a v} {n : ℕ}
theorem send_fast (h : a.Stable) (hv : Stops n v) (i : I) : Fast (send a Y v i) := by
  apply Fast.finite_sum
  intro k
  exact (Fast.cat (h.response_fast _ _ _) (hv.peeling _ _).fast).scaled _

theorem result_fast (h : a.Stable) (hv : Stops n v) : Fast (result a Y v) := by
  apply Fast.finite_sum
  intro k
  exact (Fast.cat (h.margin _ _) (hv.peeling _ _).fast).scaled _

end
end Theory.KitaevCut.Inset.Machine.Odd
