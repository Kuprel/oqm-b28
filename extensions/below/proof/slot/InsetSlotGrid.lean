import InsetSlotSpan

/-!
# The three arrays of central directions
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
open Shell Ends.Line Matrix Finset
noncomputable section
variable {a b : Side} {p : Plan}

def grid (p : Plan) (k i : ℕ) := p.image (k*988+i)

theorem Checked.columns (h : p.Checked a b) {k : ℕ} (hk : k < 3) :
    Near ((Frame.ord 26).times (Frame.ord 38)) (Frame.ord 525)
      (slab 525 (p.grid k)) scale (bundle (p.cols k)) (1/2^223) := by
  have hv : ∀ i < 988, k*988+i < 2964 := by omega
  refine ⟨h.image.selected (p := fun i => k*988+i) hv,scale_pos,?_⟩
  rintro ⟨i,j⟩ t
  have he := h.close (pos_lt hk i.isLt j.isLt) _ t.isLt
  simp only [bundle,cols,of_apply,Matrix.sub_apply,Board.mat,Frame.ord,Frame.times,grid,
    slab,Board.raw] at he ⊢
  rw [show k*988+(i.val*38+j.val) = pos k i j by unfold pos; omega]
  exact he

theorem Checked.root (h : p.Checked a b) :
    Near ((Frame.ord 26).times (Frame.ord 38)) (Frame.ord 525)
      (slab 525 (p.grid 0)) scale (bundle (fun t => (p.triples t).x)) (1/2^223) :=
  h.columns (by decide : 0 < 3)

theorem Checked.child (h : p.Checked a b) (d : Bool) :
    Near ((Frame.ord 26).times (Frame.ord 38)) (Frame.ord 525)
      (slab 525 (p.grid (if d then 2 else 1))) scale
      (bundle (fun t => (p.triples t).z d)) (1/2^223) := by
  cases d
  · exact h.columns (by decide : 1 < 3)
  · exact h.columns (by decide : 2 < 3)

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
