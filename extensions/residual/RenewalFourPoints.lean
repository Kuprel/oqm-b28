import RenewalCubic

/-!
# Enclosing an interval by four finite residual tests

Use affine coordinates in which the interval is [0,1]. The other
two nodes are far enough away that much weaker tests suffice there.
The sum of the absolute values of the two outer weights is at most
1/(4 * 1000 * 1001).
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset
noncomputable section

theorem AtMost.times {r K : ℝ} {f : Series} (h : AtMost r K f) {c : ℝ} (hc : 0 ≤ c) :
    AtMost r (c*K) (c • f) := by
  refine ⟨mul_nonneg hc h.nonneg, fun s => ?_⟩
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.bound s) (sq_nonneg c))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => le_of_eq ?_
  rw [size_smul,abs_of_nonneg hc]
  ring

namespace Machine.Cubic

def outer (t : ℝ) := t*(1-t)*(1001-t)/(1000*1001*2001)
def inner (t : ℝ) := (1-t)*(1000+t)*(1001-t)/(1000*1001)
def total (t : ℝ) := t*(1-t)/(1000*1001)

variable {t : ℝ} {f : ℝ → Series}

set_option maxHeartbeats 700000 in
theorem formula (h : Cubic f) (t : ℝ) :
    f t = inner t • f 0 + inner (1-t) • f 1 +
      outer t • (-f (-1000)) + outer (1-t) • (-f 1001) := by
  obtain ⟨a,b,c,d,h⟩ := h
  funext w
  simp only [h, inner, outer, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem signs (h : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ inner t ∧ 0 ≤ outer t := by
  have ht := h.1
  have hu : 0 ≤ 1-t := by linarith [h.2]
  have hv : 0 ≤ 1001-t := by linarith [h.2]
  unfold inner outer
  constructor <;> positivity

theorem weights (t : ℝ) :
    inner t + inner (1-t) = 1 + total t ∧ outer t + outer (1-t) = total t := by
  unfold inner outer total
  constructor <;> ring

theorem max_weight (t : ℝ) : total t ≤ 1/(4*1000*1001) := by
  unfold total
  linarith [sq_nonneg (2*t-1)]

theorem enclose {r A B C : ℝ} (h : Cubic f) (hr : 0 ≤ r)
    (h0 : AtMost r A (f 0)) (h1 : AtMost r A (f 1))
    (hl : AtMost r B (f (-1000))) (hu : AtMost r B (f 1001))
    (hc : A+(A+B)/(4*1000*1001) ≤ C) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    AtMost r C (f t) := by
  obtain ⟨h2,h3⟩ := signs ht
  obtain ⟨h4,h5⟩ := signs (show 1-t ∈ Set.Icc (0:ℝ) 1 from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  rw [h.formula]
  apply ((((h0.times h2).add (h1.times h4) hr).add (hl.neg.times h3) hr).add
    (hu.neg.times h5) hr).enlarge
  have hw := mul_le_mul_of_nonneg_right (max_weight t) (add_nonneg h0.nonneg hl.nonneg)
  obtain ⟨ha,hb⟩ := weights t
  linarith [congrArg (fun z => z*A) ha, congrArg (fun z => z*B) hb]

end Machine.Cubic
end
end Theory.KitaevCut.Renewal
