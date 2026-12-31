import AccumPowers

/-!
# Summing all positions of one distinguished step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n} {P C J : Mat n}

def places (P C : Mat n) (k : ℕ) :=
  ∑ i ∈ range k, P ^ i * C * P ^ (k - (i+1))

theorem places_zero (P C : Mat n) : places P C 0 = 0 := by
  simp [places]

theorem places_succ (P C : Mat n) (k : ℕ) :
    places P C (k+1) = places P C k * P + P ^ k * C := by
  rw [places,places,sum_range_succ,Finset.sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show k+1-(i+1) = k-(i+1)+1 by omega,pow_succ,← Matrix.mul_assoc]
  · rw [Nat.sub_self,pow_zero,mul_one]

theorem places_add (P C : Mat n) (k j : ℕ) :
    places P C (k+j) = places P C k * P ^ j + P ^ k * places P C j := by
  induction j with
  | zero => simp [places_zero]
  | succ j ih =>
    rw [← add_assoc,places_succ,ih,places_succ,pow_add,pow_succ,add_mul,mul_add]
    simp only [Matrix.mul_assoc,add_assoc]

theorem places_scale (h : ℝ) (P C : Mat n) (k : ℕ) :
    places (h • P) (h • C) k = h ^ k • places P C k := by
  induction k with
  | zero => rw [places_zero,places_zero,smul_zero]
  | succ k ih =>
    rw [places_succ,ih,places_succ,smul_pow,pow_succ]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,mul_comm h]

theorem places_bound (h : Tendsto (fun k : ℕ => P ^ k) atTop (𝓝 J)) (C : Mat n) :
    ∃ B : ℝ, ∀ k : ℕ, ‖places P C k‖ ≤ k * B := by
  obtain ⟨B,hB⟩ := h.norm.bddAbove_range
  have hb (i : ℕ) : ‖P ^ i‖ ≤ B := hB (Set.mem_range_self i)
  have hp : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  refine ⟨B * ‖C‖ * B,fun k => ?_⟩
  rw [places]
  apply (norm_sum_le _ _).trans
  have h1 (i : ℕ) : ‖P ^ i * C * P ^ (k - (i+1))‖ ≤ B * ‖C‖ * B := by
    apply (norm_mul_le _ _).trans
    have h2 : ‖P ^ i * C‖ ≤ B * ‖C‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
    exact mul_le_mul h2 (hb _) (norm_nonneg _) (by positivity)
  exact (sum_le_sum (s:=range k) (fun i _ => h1 i)).trans (by simp)

end
end Theory.KitaevCut.Accum
