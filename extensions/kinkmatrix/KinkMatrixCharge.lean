import KinkMatrixRows

/-!
# The signed charge applied to each column, with denominator 4000
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

def swap : ∀ n, ZM n k → ZM n k
  | 0, X => X
  | _+1, X => stack (snd X) (fst X)

noncomputable def charge (p : ℤ) : ∀ n, ZM n k → ZM n k
  | 0, X => scale (4*p-4000) X
  | n+1, X =>
    stack (plus (charge p n (fst X)) (scale (4*p) (snd X)))
      (sub (scale (4*p) (fst X))
        (plus (charge p n (snd X)) (scale 8000 (swap n (snd X)))))

theorem swap_apply (X : ZM n k) (x : V k) :
    put (swap n X) x = T n *ᵥ put X x := by
  cases n with
  | zero => rw [swap,T,one_mulVec]
  | succ n =>
    rw [swap,put_stack,put_fst,put_snd]
    apply by_parts
    · rw [lo_both,Tlo]
    · rw [hi_both,Thi]

theorem charge_apply (p : ℤ) (X : ZM n k) (x : V k) :
    put (charge p n X) x = (4000:ℝ) • (D ((p:ℝ)/1000) n *ᵥ put X x) := by
  induction n with
  | zero =>
    rw [charge,put_scale,D,smul_mulVec,one_mulVec]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    module
  | succ n ih =>
    rw [charge,put_stack,put_plus,put_sub,put_plus,put_scale,put_scale,put_scale,
      ih,ih,swap_apply,put_fst,put_snd,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat]
    apply by_parts
    · rw [lo_both,lo_scale,Dlo]
      module
    · rw [hi_both,hi_scale,Dhi]
      module

theorem affine_action (s t a b : ℝ) (h : s+t = 1) (v : V n) :
    s • (D a n *ᵥ v) + t • (D b n *ᵥ v) = D (s*a+t*b) n *ᵥ v := by
  rw [affine a 0,affine b 0,affine (s*a+t*b) 0,
    add_mulVec,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec]
  have e : s • (D 0 n *ᵥ v) + t • (D 0 n *ᵥ v) = D 0 n *ᵥ v := by
    rw [← add_smul,h,one_smul]
  linear_combination (norm := module) (1:ℝ) • e

end
end Theory.KitaevCut.KinkMatrix
