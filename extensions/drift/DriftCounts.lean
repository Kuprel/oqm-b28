import DriftOdds

/-!
# Comparing the marks with the number of unrestricted pairs
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def bothStarts (n k : ℕ) := oneSite (half n k) * half n k (vac n)

def signal (n k : ℕ) (d t : ℝ) :=
  put t (chosenSingle n k) - put t (chosenEmpty n k) + d * put t (bothStarts n k)

theorem label (t s : ℝ) (n k : ℕ) :
    t • (word n t s k *ᵥ free n) =
      (2 * (lead n t s)⁻¹ ^ k) • (fun x => put t (pick n k x)) := by
  rw [eval_pick,word,distinguished,step,places_scale,places_linear,places_linear]
  simp only [smul_mulVec,smul_smul]
  ring_nf

theorem scaled (t s : ℝ) (n k : ℕ) :
    step n t s ^ k *ᵥ free n = ((lead n t s)⁻¹ ^ k) • (fun x => put t (half n k x)) := by
  rw [put_half,step,smul_pow,smul_mulVec]
  rfl

theorem both (t s : ℝ) (n k : ℕ) :
    t * gain (step n t s ^ k *ᵥ free n) (word n t s k *ᵥ free n) =
      ((lead n t s)⁻¹ ^ k)^2 * 2 * (put t (chosenSingle n k) - put t (chosenEmpty n k)) := by
  rw [← gain_right,label,scaled,gain_scale,gain_right]
  simp only [gain,chosenSingle,chosenEmpty,map_mul,oneSite_put]
  ring

theorem pair_identity (n k : ℕ) (t s : ℝ) :
    singleSum (step n t s ^ k *ᵥ free n) * record (step n t s ^ k) =
      ((lead n t s)⁻¹ ^ k)^2 * put t (bothStarts n k) := by
  simp only [record,scaled,single_scale,Pi.smul_apply,smul_eq_mul,bothStarts,map_mul,oneSite_put]
  ring

theorem signed_identity (n k : ℕ) (t s d : ℝ) :
    2 * ((lead n t s)⁻¹ ^ k)^2 * signal n k d t =
      t * gain (step n t s ^ k *ᵥ free n) (word n t s k *ᵥ free n) +
      2*d * (singleSum (step n t s ^ k *ᵥ free n) * record (step n t s ^ k)) := by
  rw [signal,both,pair_identity]
  ring

end
end Theory.KitaevCut.Drift
