import RenewalChargeTests

/-!
# Stripping zero runs in the conjugated coordinates

The only nonzero coefficient of the matching column at length
k is the all-zero word, with coefficient r to the power minus k.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

def zeroStrip (r : ℝ) : Series
  | [] => 1
  | false :: w => r⁻¹ * zeroStrip r w
  | true :: _ => 0

theorem strip_bit (r : ℝ) : tailAt false (zeroStrip r) = r⁻¹ • zeroStrip r := rfl

theorem strip_high (r : ℝ) : tailAt true (zeroStrip r) = 0 := rfl

theorem remove_scale_input (d : Bool) (n : ℕ) (c : ℝ) (f u : Series) :
    remove d n (c • f) u = c • remove d n f u := by
  induction n generalizing f u with
  | zero => simp only [remove,Pi.smul_apply,smul_eq_mul,smul_smul]
  | succ n ih => simp only [remove,tailAt_smul,ih,smul_add]

theorem remove_zero_input (d : Bool) (n : ℕ) (u : Series) : remove d n 0 u = 0 := by
  simpa using remove_scale_input d n 0 0 u

theorem strip_term (r : ℝ) (k : ℕ) (f : Series) (w : Word) :
    remove false k (zeroStrip r) f w =
    r⁻¹ ^ k * f (List.replicate k false ++ w) := by
  induction k generalizing f with
  | zero => simp [remove,zeroStrip]
  | succ k ih =>
    rw [remove,strip_bit,strip_high,remove_zero_input,add_zero,remove_scale_input,
      Pi.smul_apply,smul_eq_mul,ih,takeBit,tailAt,List.replicate_succ,List.cons_append,
      pow_succ]
    ring

variable {r : ℝ}

theorem peel_strip (hr : r ≠ 0) (u : Series) :
    peel false (zeroStrip r) (coord r u) = coord r (leftRun u) := by
  funext w
  rw [peel,coord,leftRun,run,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [strip_term,coord,List.length_append,List.length_replicate,pow_add,Renewal.front,
    ← _root_.mul_assoc,← _root_.mul_assoc,← mul_pow,inv_mul_cancel₀ hr,one_pow,one_mul]

theorem reflected_coord (r : ℝ) (u : Series) : reflected (coord r u) = coord r (reflected u) := by
  funext w
  simp [coord,reflected]

theorem reflected_left (u : Series) : reflected (leftRun (reflected u)) = run Renewal.back u := by
  funext w
  simp [leftRun,reflected,run,Renewal.back,Renewal.front,List.reverse_replicate]

theorem peel_strip_back (hr : r ≠ 0) (u : Series) :
    peel true (zeroStrip r) (coord r u) = coord r (run Renewal.back u) := by
  rw [reverse_peel,reflected_coord,peel_strip hr,reflected_coord,reflected_left]

end
end Theory.KitaevCut.Renewal.Ends
