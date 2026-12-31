import AccumPairs

/-!
# Relating the integer test to the normalized matrix comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem places_linear (a : ℝ) (P C : Mat n) (k : ℕ) :
    places P (a • C) k = a • places P C k := by
  simp only [places,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum]

theorem pick_relation (t : ℝ) (n k : ℕ) :
    t • (marked t n k *ᵥ free n) =
      (2 * (scale n t)⁻¹ ^ k) • (fun x => put t (pick n k x)) := by
  rw [eval_pick,marked,tick,kernel,places_scale,places_linear,places_linear]
  simp only [smul_mulVec,smul_smul]
  ring_nf

theorem normal_path (t : ℝ) (n k : ℕ) :
    kernel t n ^ k *ᵥ free n = ((scale n t)⁻¹ ^ k) • (fun x => put t (half n k x)) := by
  rw [put_half,kernel,smul_pow,smul_mulVec]
  rfl

theorem gain_right (a : ℝ) (x y : Vec n) :
    gain x (a • y) = a * gain x y := by
  simp only [gain,single_scale,Pi.smul_apply,smul_eq_mul]
  ring

theorem gain_counts (t : ℝ) (n k : ℕ) :
    t * gain (kernel t n ^ k *ᵥ free n) (marked t n k *ᵥ free n) =
      ((scale n t)⁻¹ ^ k)^2 * 2 * (put t (chosenSingle n k) - put t (chosenEmpty n k)) := by
  rw [← gain_right,pick_relation,normal_path,gain_scale,gain_right]
  simp only [gain,chosenSingle,chosenEmpty,map_mul,oneSite_put]
  ring

theorem record_counts (t : ℝ) (n k : ℕ) :
    (record (kernel t n ^ k))^2 = ((scale n t)⁻¹ ^ k)^2 * put t (homePair n k) := by
  rw [record,normal_path,Pi.smul_apply,smul_eq_mul,homePair,map_mul]
  ring

theorem total_scaled (t : ℝ) (n k d : ℕ) :
    ((scale n t)⁻¹ ^ k)^2 * total n k d t =
      ((d:ℝ)+1) * (t * gain (kernel t n ^ k *ᵥ free n) (marked t n k *ᵥ free n)) +
      d * (record (kernel t n ^ k))^2 := by
  rw [gain_counts,record_counts,total]
  ring

end
end Theory.KitaevCut.Accum
