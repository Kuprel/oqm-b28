import RenewalBoundaryRank

/-!
# Parity of a crossing

A nonzero response product meets on at least one word. Its sign
occurs twice, so the crossing has the same parity as the disjoint
part of the multiplier.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

theorem meet_some {p q : Series} (h : strict p q ≠ 0) :
    ∃ w : Word, p w ≠ 0 ∧ q w ≠ 0 := by
  by_contra hk
  have h0 (w : Word) : p w * q w = 0 := by
    by_cases hp : p w = 0
    · simp [hp]
    have hq : q w = 0 := by
      by_contra hn
      exact hk ⟨w,hp,hn⟩
    simp [hq]
  apply h
  simp [strict,pair,coord_one,h0]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

theorem Basis.Valid.advance_tag (h : a.Valid) (w : Word) (i j : I) :
    a.tag i * a.advance w i j = sign w * a.tag j * a.advance w i j := by
  induction w generalizing i with
  | nil =>
    by_cases hij : i = j <;> simp [advance,sign,Matrix.one_apply,hij]
  | cons c w ih =>
    have he : sign (c :: w) = sign [c] * sign w := sign_append [c] w
    simp only [advance,Matrix.mul_apply,Finset.mul_sum,he]
    apply Finset.sum_congr rfl
    intro k _
    rw [← _root_.mul_assoc,h.next]
    calc
      _ = sign [c] * a.trans c i k * (a.tag k * a.advance w k j) := by ring
      _ = _ := by rw [ih]; ring

theorem coupling_tag (ha : a.Valid) (hb : b.Valid) {i k : I} {j l : J}
    (h : coupling a b i j k l ≠ 0) : a.tag i * b.tag j = a.tag k * b.tag l := by
  obtain ⟨w,hp,hq⟩ := meet_some h
  have h₁ := mul_right_cancel₀ hp (ha.advance_tag (Basis.order true w) i k)
  have h₂ := mul_right_cancel₀ hq (hb.advance_tag (Basis.order false w) j l)
  rw [h₁,h₂]
  simp only [Basis.order,↓reduceIte,Bool.false_eq_true,sign_reverse]
  calc
    _ = (sign w * sign w) * (a.tag k * b.tag l) := by ring
    _ = _ := by rw [sign_square,one_mul]

theorem crossing_switch (ha : a.Valid) (hb : b.Valid) {Y : Matrix I I ℝ} {H : Matrix J J ℝ}
    (ht : switch a.tag b.tag (tensors Y H)) : switch a.tag b.tag (crossing a b Y H) := by
  intro x y hxy
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ z : I × J, Y y.1 z.1 * H x.2 z.2 * coupling a b z.1 z.2 x.1 y.2 ≠ 0 from hxy)
  obtain ⟨hh,hc⟩ := mul_ne_zero_iff.mp hz
  have hn := ht (y.1,x.2) (z.1,z.2) hh
  change a.tag z.1 * b.tag z.2 * a.tag y.1 * b.tag x.2 = -1 at hn
  rw [coupling_tag ha hb hc] at hn
  linarith only [hn]

theorem Model.Valid.supported {m : Model I J} {c : Row} (h : m.Valid c) : m.Supported := by
  intro x y hy hx
  have ht := crossing_switch h.forms.left h.forms.right h.odd
  have h0 (C : Joint I J) (hc : switch m.data.a.tag m.data.b.tag C) : C x y = 0 := by
    by_contra hn
    have he := hc x y hn
    unfold retained at hy
    rw [hy,one_mul] at he
    exact hx he
  rw [overlap,Matrix.sub_apply,h0 _ h.off,h0 _ ht,sub_self]

end
end Theory.KitaevCut.Renewal.Ends
