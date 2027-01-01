import KinkMatrixRows

/-!
# Exact column operations for reflection and last-bit averaging
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

noncomputable def copy : ∀ n, ZM n k → ZM (n+1) k
  | 0, X => stack X X
  | n+1, X => stack (copy n (fst X)) (copy n (snd X))

noncomputable def parity : ∀ n, ZM n k → ZM n k
  | 0, X => X
  | n+1, X => stack (parity n (fst X)) (scale (-1) (parity n (snd X)))

noncomputable def raw : ∀ n, ZM n k → ZM n k
  | 0, X => X
  | n+1, X => plus (copy n (raw n (fst X))) (parity (n+1) (copy n (raw n (snd X))))

noncomputable def sumLast : ∀ n, ZM (n+1) k → ZM n k
  | 0, X => plus (fst X) (snd X)
  | n+1, X => stack (sumLast n (fst X)) (sumLast n (snd X))

theorem copy_apply (X : ZM n k) (x : V k) :
    put (copy n X) x = dup n (put X x) := by
  induction n with
  | zero =>
    rw [copy,put_stack]
    apply by_parts
    · rw [lo_both,dlo0]
    · rw [hi_both,dhi0]
  | succ n ih =>
    rw [copy,put_stack,ih,ih,put_fst,put_snd]
    apply by_parts
    · rw [lo_both,dlo]
    · rw [hi_both,dhi]

theorem parity_apply (X : ZM n k) (x : V k) :
    put (parity n X) x = L n *ᵥ put X x := by
  induction n with
  | zero => rw [parity,L,one_mulVec]
  | succ n ih =>
    rw [parity,put_stack,put_scale,Int.cast_neg,Int.cast_one,neg_one_smul,
      ih,ih,put_fst,put_snd]
    apply by_parts
    · rw [lo_both,Llo]
    · rw [hi_both,Lhi]

theorem raw_apply (X : ZM n k) (x : V k) :
    f^n • put (raw n X) x = walsh n (put X x) := by
  induction n with
  | zero => rw [raw,walsh,pow_zero,one_smul]
  | succ n ih =>
    rw [raw,put_plus,parity_apply,copy_apply,copy_apply,pow_succ',mul_smul,smul_add,
      ← dscale,← mulVec_smul,← dscale,ih,ih,put_fst,put_snd,walsh]
    rfl

theorem sumLast_apply (X : ZM (n+1) k) (x : V k) :
    put (sumLast n X) x = (2:ℝ) • avg n (put X x) := by
  induction n with
  | zero =>
    rw [sumLast,put_plus,put_fst,put_snd]
    funext i
    cases i
    change lo (put X x) () + hi (put X x) () = 2*((lo (put X x) ()+hi (put X x) ())/2)
    ring
  | succ n ih =>
    rw [sumLast,put_stack,ih,ih,put_fst,put_snd]
    apply by_parts
    · rw [lo_both,lo_scale,KinkWindow.avg_lo]
    · rw [hi_both,hi_scale,KinkWindow.avg_hi]

end
end Theory.KitaevCut.KinkMatrix
