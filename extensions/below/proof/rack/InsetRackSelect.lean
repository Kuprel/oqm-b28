import InsetRackMask

/-!
# Extracting an empty column and both whole children from a triple
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Ends.Line.Rim
open Guard (Rows)
noncomputable section
open Ends.Basis KitaevCheck
variable {w : Lamp} {x y : Arch} {X : Rows} {z : Bool → Rows} {A : Board}
    {n : ℕ} {N : Type} [Fintype N] {s : Frame N}
    {T : N → Line.Triple (Fin x.n) (Fin y.n)}

namespace Links

theorem read_vac {m : ℕ} (M : Matrix (Fin m) (Fin y.n) ℝ)
    (hv : y.a.s.vacuum < y.n) (i : Fin m) (t : Unit) :
    (M * y.model.a.readᵀ) i t = M i ⟨_,hv⟩ := by
  let k : Fin y.n := ⟨_,hv⟩
  have h (j : Fin y.n) : y.model.a.read t j = if j = k then 1 else 0 := by
    simp [Arch.model,Rotor.spec,Shell.Side.basis,Fin.ext_iff,k]
  simp [Matrix.mul_apply,h,k]

theorem select_vac (y : Arch) (X : Rows) (z : Bool → Rows) (i : ℕ) :
    select y X z (i*width y.n+0) = X (i*y.n+y.a.s.vacuum) := by
  have hp : 0 < width y.n := by unfold width; omega
  unfold select
  rw [Nat.mul_add_mod_of_lt hp,Frame.quotient hp,ite_eq_left rfl]

theorem select_child (y : Arch) (X : Rows) (z : Bool → Rows)
    (i : ℕ) (d : Bool) (j : Fin y.n) :
    select y X z (i*width y.n+y.small.extra.val (.inr (d,j))) = z d (i*y.n+j.val) := by
  have hh : y.small.extra.val (.inr (d,j)) < width y.n := y.small.extra.bound _
  unfold select Metal.part
  rw [Nat.mul_add_mod_of_lt hh,Frame.quotient hh]
  have hj := j.isLt
  cases d
  · simp [Arch.small,Frame.ord,Frame.extra,Frame.plus,Frame.single,Frame.bit,Frame.times,
      show ¬y.n < 1+j.val by omega,Nat.mod_eq_of_lt hj]
  · simp [Arch.small,Frame.ord,Frame.extra,Frame.plus,Frame.single,Frame.bit,Frame.times,
      show y.n < 1+(y.n+j.val) by omega,Nat.mod_eq_of_lt hj]

theorem Checked.spread (h : Checked w x y s.n X z A)
    (hw : Fits (x.n * width y.n) s.n (slab s.n w.c)) (hv : y.a.s.vacuum < y.n)
    (hx : Spur.smallNear x y.n s X (fun t => (T t).x) (1/2^223))
    (hz : ∀ d, Spur.smallNear x y.n s (z d) (fun t => (T t).z d) (1/2^223)) :
    Near (x.small.times y.small.extra) s (slab s.n w.c) scale
      (bundle fun t => (T t).spread y.model.a) (1/2^223) := by
  have hg := h.image
  simp only [Links.image,decide_eq_true_eq] at hg
  refine ⟨hw,scale_pos,?_⟩
  rintro ⟨i,j⟩ t
  change |(T t).spread y.model.a i j -
    ((digit (w.c (i.val*width y.n+y.small.extra.val j)) (s.val t) : ℤ) - radius : ℤ) /
      (scale:ℝ)| ≤ _
  rw [hg _ (comp_index i.isLt (show y.small.extra.val j < width y.n from y.small.extra.bound j))]
  rcases j with u|⟨d,j⟩
  · have hh : y.small.extra.val (.inl u) = 0 := rfl
    rw [hh,select_vac]
    simp only [Line.Triple.spread,of_apply,Sum.elim_inl,read_vac _ hv]
    exact hx.close (i,⟨_,hv⟩) t
  · rw [select_child]
    exact (hz d).close (i,j) t

end Links

end
end Theory.KitaevCut.Inset.Machine.Iron
