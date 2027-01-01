import ReflectCutCopy

/-!
# Adding a bit on the right intertwines the charge
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem lo_add (x y : V (n+1)) : lo (x+y) = lo x + lo y := rfl
theorem hi_add (x y : V (n+1)) : hi (x+y) = hi x + hi y := rfl
theorem lo_sub (x y : V (n+1)) : lo (x-y) = lo x - lo y := rfl
theorem hi_sub (x y : V (n+1)) : hi (x-y) = hi x - hi y := rfl
theorem lo_scale (t : ℝ) (x : V (n+1)) : lo (t • x) = t • lo x := rfl
theorem hi_scale (t : ℝ) (x : V (n+1)) : hi (t • x) = t • hi x := rfl
theorem dlo0 (x : V 0) : lo (dup 0 x) = x := by funext i; cases i; rfl
theorem dhi0 (x : V 0) : hi (dup 0 x) = x := by funext i; cases i; rfl
theorem alo0 (x : V 0) : lo (alt x) = x := by rw [alt,Llo,L,dlo0,one_mulVec]
theorem ahi0 (x : V 0) : hi (alt x) = -x := by rw [alt,Lhi,L,dhi0,one_mulVec]

theorem Ddup (t : ℝ) (x : V n) :
    D t (n+1) *ᵥ dup n x = dup n (D t n *ᵥ x) + t • alt x := by
  induction n with
  | zero =>
    apply by_parts
    · rw [Dlo,lo_add,lo_scale,dlo0,dlo0,dhi0,alo0]
    · rw [Dhi,hi_add,hi_scale,dhi0,dhi0,dlo0,ahi0,D,smul_mulVec,one_mulVec,T,one_mulVec]
      module
  | succ n ih =>
    apply by_parts
    · rw [Dlo,lo_add,lo_scale,dlo,dhi,dlo,alo,Dlo,ih,dadd,dscale]
      abel
    · rw [Dhi,hi_add,hi_scale,dlo,dhi,dhi,ahi,Dhi,ih,Tdup,dsub,dadd,dscale,dscale]
      module

theorem Dalt (t : ℝ) (x : V n) :
    D t (n+1) *ᵥ alt x = t • dup n x - alt (D t n *ᵥ x + (2:ℝ) • (L n *ᵥ x)) := by
  induction n with
  | zero =>
    apply by_parts
    · rw [Dlo,lo_sub,lo_scale,alo0,dlo0,alo0,ahi0,D,smul_mulVec,one_mulVec,L,one_mulVec]
      module
    · rw [Dhi,hi_sub,hi_scale,ahi0,dhi0,alo0,ahi0,D,smul_mulVec,one_mulVec,L,one_mulVec,
        T,one_mulVec,smul_mulVec,one_mulVec]
      module
  | succ n ih =>
    apply by_parts
    · rw [Dlo,lo_sub,lo_scale,alo,ahi,dlo,alo,lo_add,lo_scale,Dlo,Llo,ih]
      simp only [aadd,ascale]
      module
    · rw [Dhi,hi_sub,hi_scale,alo,ahi,dhi,ahi,hi_add,hi_scale,Dhi,Lhi,mulVec_neg,
        mulVec_neg,ih,Talt]
      simp only [asub,aadd,ascale,aneg]
      module

end
end Theory.KitaevCut.ReflectCut
