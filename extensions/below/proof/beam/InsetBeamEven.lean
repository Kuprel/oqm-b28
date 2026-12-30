import InsetBeamCross

/-!
# All central root directions have even parity
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
open Shell Ends Ends.Line Matrix
noncomputable section
def even (p : Plan) (a b : Shell.Side) (r : ℕ) :=
  !oddAt a b (r/38) (r%38) || (arity (p.terms r) == 0)

theorem even_ok {p : Plan} {a b : Shell.Side} (h : ∀ r < 988, p.even a b r = true)
    (t : Fin 525) :
    Sector (a.basis 26).tag (b.basis 38).tag 1 (p.triples t).x := by
  intro i j hn
  have he := h (pos 0 i j) (by unfold pos; omega)
  unfold even at he
  rw [show pos 0 i j /38 = i by unfold pos; omega,
    show pos 0 i j %38 = j by unfold pos; omega] at he
  have hs : arity (p.terms (pos 0 i j)) ≠ 0 := by
    intro hz
    apply hn
    simp [triples,cols,coeff,exact,combine,hz,Form.total,Form.nil]
  simp only [oddAt] at he
  cases hi : a.odd i <;> cases hj : b.odd j <;>
    simp [hi,hj,hs] at he <;> simp [Side.basis,hi,hj]

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
