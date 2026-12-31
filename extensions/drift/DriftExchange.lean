import DriftShift

/-!
# The insertion commutator survives centering
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def word (n : ℕ) (t s : ℝ) (k : ℕ) := places (step n t s) (distinguished n t s) k

theorem commutes (ht : 0 < t) (s : ℝ) (n : ℕ) :
    Commute (centered n t s) (step n t s) := by
  show _ * _ = _ * _
  rw [centered,step,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,one_mul,
    Matrix.mul_smul _ s,mul_one,Matrix.mul_smul,Matrix.smul_mul,(Arrow.commute ht n).eq]

theorem first_exchange (ht : 0 < t) (s : ℝ) (n : ℕ) :
    centered n t s * distinguished n t s - distinguished n t s * centered n t s =
      step n t s * skew n - skew n * step n t s := by
  have h := congrArg (fun x : Mat n => scale n t • x) (tick_comm ht n)
  change scale n t • (_ - _) = scale n t • (_ - _) at h
  simp only [tick,Accum.kernel,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    smul_inv_smul₀ (scale_pos ht n).ne'] at h
  simp only [centered,step,distinguished,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.smul_mul,one_mul,mul_one]
  have hk := congrArg (fun x : Mat n => (lead n t s)⁻¹ • x) h
  simp only [smul_sub] at hk
  linear_combination (norm := module) hk

theorem exchange (ht : 0 < t) (s : ℝ) (n k : ℕ) :
    centered n t s * word n t s k - word n t s k * centered n t s =
      step n t s ^ k * skew n - skew n * step n t s ^ k := by
  unfold word
  induction k with
  | zero => simp [places_zero]
  | succ k ih =>
    rw [places_succ,pow_succ]
    have h1 := congrArg (fun A : Mat n => A * step n t s) ih
    have h2 := congrArg (fun A : Mat n => step n t s ^ k * A) (first_exchange ht s n)
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc, ((commutes ht s n).pow_right k).eq] at h1 h2 ⊢
    rw [Matrix.mul_assoc _ (step n t s) (centered n t s),← (commutes ht s n).eq,
      ← Matrix.mul_assoc]
    linear_combination (norm := abel_nf) h1 + h2

theorem word_split (ht : 0 < t) (s : ℝ) (n k : ℕ) :
    centered n t s * word n t s (2*k) =
      (step n t s ^ k * skew n - skew n * step n t s ^ k) * step n t s ^ k +
        word n t s k * (centered n t s * step n t s ^ k) +
        (centered n t s * step n t s ^ k) * word n t s k := by
  rw [two_mul,← exchange ht s n k]
  unfold word
  rw [places_add,Matrix.mul_add,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel_nf

end
end Theory.KitaevCut.Drift
