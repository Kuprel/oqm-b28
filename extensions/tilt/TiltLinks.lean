import TiltQuarter
import Kitaev.Half.Translation

/-!
# Moving the deleted cubic term around the physical ring
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Tilt
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open Surface Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n d : ℕ} {α : ℝ}

open scoped Fin.CommRing
open KitaevStrict

variable {N : ℕ} [NeZero N]

def cube (i : Fin N) : Register N := edge 1 i (i+1)

def removed (α : ℝ) (i : Fin N) : Register N := charge N α - α • cube i

theorem split_edge (α : ℝ) (i : Fin N) :
    edge α i (i+1) = (1-α) • b i + α • cube i := by
  rw [cube,edge,edge,Complex.ofReal_one,sub_self,zero_smul,zero_add,mul_one,
    ← Complex.coe_smul (1-α),← Complex.coe_smul α,smul_smul,mul_comm Complex.I]
  push_cast
  rfl

theorem split_all (N : ℕ) [NeZero N] (α : ℝ) :
    ∑ i : Fin N, α • cube i = charge N α - (1-α) • bsum N := by
  rw [eq_sub_iff_add_eq,add_comm,bsum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (split_edge α i).symm

theorem cube_involution (hN : 2 ≤ N) (i : Fin N) : cube i * cube i = 1 := by
  have hh : cube i = b i * bond i := by
    rw [cube,edge,Complex.ofReal_one,sub_self,zero_smul,zero_add,mul_one,
      bond,mul_smul_comm,mul_assoc]
  have hc : b i * bond i = bond i * b i := by
    rw [bond,mul_smul_comm,smul_mul_assoc,comm_two (b_anti (succ_ne hN i).symm) (bc_anti i i)]
  rw [hh,mul_assoc,← mul_assoc (bond i),← hc,mul_assoc,bond_sq,mul_one,b_sq]

theorem remove_last (n : ℕ) (α : ℝ) :
    removed α (Fin.last n) = block n α := by
  rw [removed,block,ring_line]
  have h := split_edge α (Fin.last n)
  rw [Fin.last_add_one] at h
  rw [h,← add_assoc,add_sub_cancel_right]

theorem translate_edge (σ : Equiv.Perm (Fin N)) {U : unitary (Register N)}
    (h : JW.Implements U σ) (ht : ∀ i, σ (i+1) = σ i + 1)
    (α : ℝ) (i : Fin N) :
    U.val * edge α i (i+1) = edge α (σ i) (σ i+1) * U.val := by
  rw [edge,edge,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    h.1,← mul_assoc U.val,← mul_assoc U.val,h.1,mul_assoc (b (σ i)),h.1,ht,
    mul_assoc,mul_assoc,h.2]
  simp only [mul_assoc]

theorem translate_removed (i j : Fin N) (α : ℝ) :
    ∃ U : unitary (Register N), U.val * removed α i = removed α j * U.val := by
  let σ := Equiv.addLeft (j-i)
  obtain ⟨U,hU⟩ := JW.permute σ
  have ht : ∀ k, σ (k+1) = σ k + 1 := fun k => (add_assoc (j-i) k 1).symm
  have h := translate_edge σ hU ht
  have e : U.val * charge N α = charge N α * U.val := by
    change U.val * (∑ k : Fin N, edge α k (k+1)) = (∑ k : Fin N, edge α k (k+1)) * U.val
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv σ _ _ (h α)
  have hj : σ i = j := sub_add_cancel j i
  refine ⟨U,?_⟩
  rw [removed,removed,mul_sub,sub_mul,e,mul_smul_comm,smul_mul_assoc,cube,cube,h,hj]

end
end Theory.KitaevBlock.Tilt
