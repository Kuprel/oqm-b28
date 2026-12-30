import RenewalRealization

/-!
# Four finite tests imply the full residual estimate

Parameterize the path relative to an arbitrary center. The end tests
are complemented by two much looser tests farther out. Only the inner
interval requires estimates on the linearized equation.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open Set
noncomputable section

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def time (e l u x : ℝ) := l-e+(u-l)*x

structure Segment (M : Model E) (N : Model F) (e r l u A B : ℝ) : Prop where
  center : M.Seed e r
  direction : N.Seed 1 r
  left : Sample M N e r (time e l u 0) A
  right : Sample M N e r (time e l u 1) A
  past : Sample M N e r (time e l u (-1000)) B
  future : Sample M N e r (time e l u 1001) B

variable {M : Model E} {N : Model F} {e r l u A B p C : ℝ}

theorem Segment.even (h : Segment M N e r l u A B) (t : ℝ) :
    grade (M.W+t • N.W) = M.W+t • N.W := by
  rw [grade_add,grade_smul,h.center.even,h.direction.even]

theorem Segment.empty (h : Segment M N e r l u A B) (p : ℝ) :
    (M.W+(p-e) • N.W) [] = p/2 := by
  rw [Pi.add_apply, Pi.smul_apply,smul_eq_mul,h.center.empty,h.direction.empty]
  ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Segment.weighted (h : Segment M N e r l u A B) (hr : 1 < r) (t : ℝ) :
    Weighted r (M.W+t • N.W) :=
  h.center.contract.weighted.add (h.direction.contract.weighted.smul t) (by linarith)

theorem Segment.error (h : Segment M N e r l u A B) (hr : 1 < r)
    (hw : l < u) (hc : A+(A+B)/(4*1000*1001) ≤ C) (hp : p ∈ Icc l u) :
    AtMost r C (G p (M.W+(p-e) • N.W)) := by
  have hq : 0 < u-l := sub_pos.mpr hw
  let x := (p-l)/(u-l)
  have hx : x ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hp.1) hq.le, (div_le_one hq).mpr (by linarith [hp.2])⟩
  have ht : l-e+(u-l)*x = p-e := by
    unfold x
    rw [mul_div_cancel₀ _ hq.ne']
    ring
  have hf := (residual_cubic hr h.center.contract.weighted
    h.direction.contract.weighted e).reparam (l-e) (u-l)
  have hb := hf.enclose (by linarith) (h.left.output hr) (h.right.output hr)
    (h.past.output hr) (h.future.output hr) hc hx
  simpa only [ht,add_sub_cancel] using hb

end
end Theory.KitaevCut.Renewal.Machine
