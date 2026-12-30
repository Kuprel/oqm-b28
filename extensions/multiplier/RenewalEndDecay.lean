import RenewalRightMetric

/-!
# Decay from a finite Lyapunov inequality

An ordinary storage inequality at one radius above one works for
every coordinate of a basis. The two directions read reversed words.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer Matrix
noncomputable section

theorem reverse_weight {r : ℝ} {p : Series} (h : Weighted r p) : Weighted r (reflected p) :=
  (amp_ball h).reflected.weighted

theorem margin_reverse {r : ℝ} {p : Series} (h : Margin r p) : Margin r (reflected p) := by
  obtain ⟨s,hs,hg⟩ := h
  exact ⟨s,hs,reverse_weight hg⟩

theorem margin_shift {r t : ℝ} {p : Series} (h : Margin 1 p) (ht : 0 < t)
    (hr : r*t = 1) : Margin r (coord t p) := by
  obtain ⟨s,hs,hp⟩ := h
  refine ⟨s/t,(lt_div_iff₀ ht).mpr (by rw [hr]; exact hs),?_⟩
  have h0 : AtMost (s/t) (amp s p) (coord t p) := by
    apply AtMost.of_words (amp_nonneg _ _)
    intro W
    simpa only [Lengths.point,coord,← _root_.mul_assoc,← mul_pow,div_mul_cancel₀ _ ht.ne']
      using (amp_ball hp).words W
  exact h0.weighted

theorem part_decay {r : ℝ} (hr : 0 < r) {z : Part}
    (ha : Margin 1 z.inputL) (hb : Margin 1 z.inputR)
    (hc : Margin 1 z.outputL) (hd : Margin 1 z.outputR) : (z.scaled r).Decay r :=
  ⟨margin_shift ha hr (inv_mul_cancel₀ hr.ne'),
    margin_reverse (margin_shift hb hr (inv_mul_cancel₀ hr.ne')),
    margin_shift hc (inv_pos.mpr hr) (mul_inv_cancel₀ hr.ne'),
    margin_shift hd (inv_pos.mpr hr) (mul_inv_cancel₀ hr.ne')⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def Basis.move (b : Basis I) (i : Bool) (x : Matrix I Unit ℝ) := b.trans i * x

def Basis.Stable (b : Basis I) : Prop :=
  ∃ (r : ℝ) (P : Matrix I I ℝ), 1 < r ∧ P.PosSemidef ∧
    (P - 1 - r^2 • (pull (b.trans false) P + pull (b.trans true) P)).PosSemidef

omit [DecidableEq I] in
theorem Basis.walk (b : Basis I) (w : Word) :
    Machine.walk b.move b.initial w = b.run w.reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [Machine.walk_append,ih]
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,run]
    rfl

theorem unit_output (x : Matrix I Unit ℝ) (i : I) :
    x i () ^ 2 ≤ box 1 1 x := by
  simp only [box,Matrix.mul_one,trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_unique,← sq]
  exact Finset.single_le_sum (f := fun j => x j () ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

omit [DecidableEq I] in
theorem mono_pull (P A : Matrix I I ℝ) (x : Matrix I Unit ℝ) :
    box (pull A P) 1 x = box P 1 (A * x) := by
  simp only [box,pull,Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_one]

theorem Basis.Stable.margin {b : Basis I} (hb : b.Stable) (left : Bool) (i : I) :
    Margin 1 (b.col left i) := by
  obtain ⟨r,P,hr,hp,h⟩ := hb
  have hx : Machine.Storage b.move r (fun x => x i ()) (box P 1) := by
    refine ⟨fun x => box_nn hp Matrix.PosSemidef.one x,?_⟩
    intro x
    have hz := box_nn h (Matrix.PosSemidef.one (n := Unit)) x
    rw [box_sub_left,box_sub_left,box_scalar_left,box_add_left,mono_pull,mono_pull] at hz
    simp only [Machine.push,Basis.move]
    linarith only [hz,unit_output x i]
  have he : Machine.series b.move (fun x => x i ()) b.initial = b.col true i := by
    funext w
    simp [Machine.series,b.walk,Basis.col,Basis.order]
  have hq := hx.weighted b.initial
  rw [he] at hq
  refine ⟨r,hr,?_⟩
  cases left
  · have hf : b.col false i = reflected (b.col true i) := by
      funext w
      simp [Basis.col,Basis.order,reflected]
    rw [hf]
    exact reverse_weight hq
  · exact hq

end
end Theory.KitaevCut.Renewal.Ends
