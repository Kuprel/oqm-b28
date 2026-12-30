import RenewalFormSectors

/-!
# Three matrix equalities for the split-coordinate comparison

After the indicated telescoping changes there are two possible
parities for the unrestricted middle and one parity pattern for the
three sections. Each comparison is a finite matrix test.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {u : Series} {n : ℕ} {s : ℝ} {P : Expr} {C : Coordinates I J}

structure Comparison (s : ℝ) (P : Expr) (C : Coordinates I J) : Prop where
  first : Uses P.1 C.Encoded
  last : Uses P.2 (fun k => C.Encoded k.2)
  pos : ZeroTest P.1 (C.restrict s)
  neg : ZeroTest P.1 (C.restrict (-s))
  center : ZeroTest P.2 (C.sections s)

theorem Comparison.open_eq (hc : Comparison s P C) (hu : Stops n u) (hs : Pure s u)
    (w : Word) : atQuad (readOpen u w) P.1 = 0 := by
  have ht : ZeroTest P.1 (C.restrict (s * sign w)) := by
    rcases sign_cases w with h|h
    · simpa only [h,mul_one] using hc.pos
    · simpa only [h,mul_neg_one] using hc.neg
  apply ht.zero (C.data u w)
  intro k hk
  obtain ⟨h₁,h₂⟩ := hc.first k hk
  exact ⟨Coordinates.restricted_frame hu hs h₁ w,Coordinates.restricted_frame hu hs h₂ w⟩

theorem Comparison.slot_eq (hc : Comparison s P C) (hu : Stops n u) (hs : Pure s u) :
    atQuad (readSlot u) P.2 = 0 := by
  apply hc.center.zero (C.dataAt u)
  intro k hk
  obtain ⟨h₁,h₂⟩ := hc.last k hk
  exact ⟨Coordinates.section_frame hu hs h₁,Coordinates.section_frame hu hs h₂⟩

theorem Comparison.vanishes (hc : Comparison s P C) : Vanishes s P := by
  intro n u hu hs _
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,hc.open_eq hu hs,hc.slot_eq hu hs,
    node_sum,Finset.sum_const_zero,zero_add]

def Certified (s : ℝ) (P : Expr) : Prop :=
  ∃ (I J M : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype M)
    (C : Coordinates I J) (t : M → Shift), Comparison s (P + move t) C

theorem Certified.vanishes (hc : Certified s P) : Vanishes s P := by
  obtain ⟨I,J,M,i,j,m,C,t,h⟩ := hc
  intro n u hu hs h0
  have he := h.vanishes hu hs h0
  rwa [map_add,move_zero hu,add_zero] at he

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
