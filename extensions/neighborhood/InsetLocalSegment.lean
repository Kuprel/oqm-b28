import InsetLocalMargin
import InsetJointProducts

/-!
# Quadratic estimates for the two finite ends of a charge pairing
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

def Controlled (r : ℝ) (f : Series → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ {n : ℕ} {u : Series}, Stops n u → |f (coord r u)| ≤ M * amp r u ^ 2

variable {f g : Series → ℝ}

theorem Controlled.add (hf : Controlled r f) (hg : Controlled r g) :
    Controlled r (fun u => f u + g u) := by
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨N,hN,hg⟩ := hg
  refine ⟨M+N,add_nonneg hM hN,fun {_ _} hu => ?_⟩
  rw [_root_.add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf hu) (hg hu))

theorem Controlled.sub (hf : Controlled r f) (hg : Controlled r g) :
    Controlled r (fun u => f u - g u) := by
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨N,hN,hg⟩ := hg
  refine ⟨M+N,add_nonneg hM hN,fun {_ _} hu => ?_⟩
  rw [_root_.add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf hu) (hg hu))

theorem segment_control (hr : 1 < r) (z : Bool) (hp : Fast p) (hq : Fast q)
    (ha : Fast a) (hb : Fast b) : Controlled r (fun u => segment z p q a b u u) := by
  let Z : Ends.Part := ⟨1,if z then closedGate else openGate,p,q,a,b⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨K,hK⟩ := (Term.regular (part_decay (z := Z) hr0 hp hq ha hb) hr).moment hr
  refine ⟨|K|,abs_nonneg _,fun {n u} hu => ?_⟩
  have h : coord r ((Z.scaled r).act u) = inserted z p q a b (coord r u) := by
    unfold Z
    cases z <;> simp only [Ends.Part.scaled,scaled_output hu hr0.ne',branch_split hu,
      mask_open,inserted,middleOf,clip,↓reduceIte,Bool.false_eq_true,one_smul]
  have hB := amp_ball (hu.weighted r)
  dsimp only
  rw [← inserted_pair (weighted_stop hu r),← h,pair_coord]
  refine (pair_abs (hK.bound hr0.le hB) hB).trans ?_
  rw [mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)

theorem charge_control (hr : 1 < r) (z : Bool) (hp : Fast p) (hq : Fast q)
    (ha : Fast a) (hb : Fast b) :
    Controlled r (fun u => localCharge 1 1 z p q a b u u - localCharge 0 1 z p q a b u u) := by
  have h (e : ℝ) (he : e ∈ Set.Icc (0:ℝ) 1) :=
    (segment_control hr z hp hq (plus_margin ha zero_le_one he) hb).add
      (segment_control hr z hp hq ha (graded_margin (bare_margin hb zero_le_one he)))
  have l := (h 1 (by norm_num)).sub (h 0 (by norm_num))
  simpa only [localCharge,one_mul,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using l

end
end Theory.KitaevCut.Inset.Neighborhood
