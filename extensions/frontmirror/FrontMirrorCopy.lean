import FrontMirrorLink

/-!
# A link acts on both last-bit extensions
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Theory.KitaevCut.FrontMirror
open ReflectCut Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization Prefix
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ}

theorem next_dup (h : i < n) (x : V n) :
    link (n+1) i *ᵥ dup n x = dup n (link n i *ᵥ x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply by_parts
      · rw [head_lo,dlo,dlo,head_lo,Tdup]
      · rw [head_hi,dhi,dhi,head_hi,Tdup]
    | succ i =>
      apply by_parts
      · rw [step_lo,dlo,dlo,step_lo,ih (by omega)]
      · rw [step_hi,dhi,dhi,step_hi,ih (by omega),dneg]

theorem next_alt (h : i < n) (x : V n) :
    link (n+1) i *ᵥ alt x = -alt (link n i *ᵥ x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply by_parts
      · change lo _ = -lo (alt (link (n+1) 0 *ᵥ x))
        rw [head_lo,alo,alo,head_lo,Talt]
      · change hi _ = -hi (alt (link (n+1) 0 *ᵥ x))
        rw [head_hi,ahi,ahi,head_hi,mulVec_neg,Talt]
    | succ i =>
      apply by_parts
      · change lo _ = -lo (alt (link (n+1) (i+1) *ᵥ x))
        rw [step_lo,alo,alo,step_lo,ih (by omega)]
      · change hi _ = -hi (alt (link (n+1) (i+1) *ᵥ x))
        rw [step_hi,ahi,ahi,step_hi,mulVec_neg,ih (by omega),aneg]

theorem last_dup (x : V n) :
    link (n+1) n *ᵥ dup n x = dup n (L n *ᵥ x) := by
  induction n with
  | zero =>
    change _ = dup 0 ((1 : Mat 0) *ᵥ x)
    rw [one_mulVec]
    apply by_parts
    · rw [head_lo]; exact one_mulVec _
    · rw [head_hi]; exact one_mulVec _
  | succ n ih =>
    apply by_parts
    · rw [step_lo,dlo,dlo,Llo,ih]
    · rw [step_hi,dhi,dhi,Lhi,dneg,ih]

theorem last_alt (x : V n) :
    link (n+1) n *ᵥ alt x = alt (L n *ᵥ x) := by
  induction n with
  | zero =>
    change _ = alt ((1 : Mat 0) *ᵥ x)
    rw [one_mulVec]
    apply by_parts
    · rw [head_lo]; exact one_mulVec _
    · rw [head_hi]; exact one_mulVec _
  | succ n ih =>
    apply by_parts
    · rw [step_lo,alo,alo,Llo,ih]
    · rw [step_hi,ahi,ahi,Lhi,mulVec_neg,aneg,ih]

end
end Theory.KitaevCut.FrontMirror
