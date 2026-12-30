import InsetJointAllowance

/-!
# The joint coefficient and the cost of a split

No triangle inequality separates the two zero runs.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

def coefficient (e : ℝ) (f g : Series) (p : Pair) :=
  e*(f p.1 * leftRun g p.2) - rightRun e f p.1 * g p.2 - 2*(f p.1 * (x ⋆ᵣ g) p.2)

def cost (e s t : ℝ) (f g : Series) (p : Pair) :=
  (s^p.1.length * t^p.2.length * coefficient e f g p)^2 / weight (width p)

theorem nonneg (e s t : ℝ) (f g : Series) (p : Pair) : 0 ≤ cost e s t f g p :=
  div_nonneg (sq_nonneg _) (weight_pos _).le

variable {f g : Series} {r s t e d : ℝ}

theorem split (hf : grade f = f) (e : ℝ) (g : Series) (w : Word) :
    bil e f g w = ∑ p ∈ eligible w, coefficient e f g p := by
  have h : grade (rightRun e f) = rightRun e f := by rw [grade_right,hf]
  simp only [bil,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,even_concat hf,even_concat h,
    coefficient,Finset.sum_sub_distrib,Finset.mul_sum]

theorem scaled {w : Word} {p : Pair} (hp : p ∈ eligible w)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (e : ℝ) (f g : Series) :
    (r^w.length * coefficient e f g p / Real.sqrt (share (r/s) (r/t) p))^2 =
    r^2 * cost e s t f g p := by
  have h0 := share_pos (div_pos hr hs) (div_pos hr ht) p
  rw [div_pow,Real.sq_sqrt h0.le,lengths hp,pow_add,pow_succ]
  unfold cost share
  rw [div_pow,div_pow]
  have := weight_pos (width p)
  field_simp
  ring

theorem per_word (hf : grade f = f) (g : Series) (e : ℝ) {w : Word}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hd : ∑ p ∈ eligible w, share (r/s) (r/t) p ≤ d^2) :
    point r (bil e f g) w ≤ d^2 * r^2 * ∑ p ∈ eligible w, cost e s t f g p := by
  let a := fun p => Real.sqrt (share (r/s) (r/t) p)
  let b := fun p => r^w.length * coefficient e f g p / a p
  have h0 := share_pos (div_pos hr hs) (div_pos hr ht)
  have h1 : ∑ p ∈ eligible w, a p ^ 2 ≤ d^2 := by
    apply le_trans _ hd
    exact le_of_eq (sum_congr rfl fun p _ => Real.sq_sqrt (h0 p).le)
  have h2 : ∑ p ∈ eligible w, b p ^ 2 = r^2 * ∑ p ∈ eligible w, cost e s t f g p := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p hp => scaled hp hr hs ht _ _ _
  have h3 : point r (bil e f g) w = (∑ p ∈ eligible w, a p * b p)^2 := by
    rw [point,split hf,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    have ha : 0 < a p := Real.sqrt_pos.mpr (h0 p)
    unfold b
    field_simp
  rw [h3,mul_assoc]
  apply (sum_mul_sq_le_sq_mul_sq _ a b).trans
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => sq_nonneg _)

end
end Theory.KitaevCut.Inset.Joint
