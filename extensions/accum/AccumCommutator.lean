import AccumWord

/-!
# A telescoping commutator for all insertion positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def tick (t : ℝ) (n : ℕ) := (scale n t)⁻¹ • ((4:ℝ) • forward n)

def marked (t : ℝ) (n k : ℕ) := places (kernel t n) (tick t n) k

theorem scaled_commute (ht : 0 < t) (n : ℕ) : Commute (D t n) (kernel t n) := by
  show _ * _ = _ * _
  rw [kernel,Matrix.mul_smul,Matrix.smul_mul,(Arrow.commute ht n).eq]

theorem tick_comm (ht : 0 < t) (n : ℕ) :
    D t n * tick t n - tick t n * D t n = kernel t n * skew n - skew n * kernel t n := by
  have hw : walk n t = scale n t • (1 : Mat n) - D t n * D t n := by
    rw [Arrow.square_eq ht n,sub_sub_cancel]
  have hc : (4:ℝ) • forward n =
      rate n t • (1 : Mat n) - (D t n * skew n + skew n * D t n) := by
    rw [charge,sub_sub_cancel]
  rw [tick,kernel,hc,hw]
  simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.mul_sub,Matrix.sub_mul,
    one_mul,mul_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel_nf

theorem marked_comm (ht : 0 < t) (n k : ℕ) :
    D t n * marked t n k - marked t n k * D t n =
      kernel t n ^ k * skew n - skew n * kernel t n ^ k := by
  unfold marked
  induction k with
  | zero => simp [places_zero]
  | succ k ih =>
    rw [places_succ,pow_succ]
    have h1 := congrArg (fun A : Mat n => A * kernel t n) ih
    have h2 := congrArg (fun A : Mat n => kernel t n ^ k * A) (tick_comm ht n)
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc, ((scaled_commute ht n).pow_right k).eq] at h1 h2 ⊢
    rw [Matrix.mul_assoc _ (kernel t n) (D t n),← (scaled_commute ht n).eq,
      ← Matrix.mul_assoc]
    linear_combination (norm := abel_nf) h1 + h2

theorem marked_split (ht : 0 < t) (n k : ℕ) :
    D t n * marked t n (2*k) =
      (kernel t n ^ k * skew n - skew n * kernel t n ^ k) * kernel t n ^ k +
        marked t n k * (D t n * kernel t n ^ k) +
        (D t n * kernel t n ^ k) * marked t n k := by
  rw [two_mul,← marked_comm ht n k]
  unfold marked
  rw [places_add,Matrix.mul_add,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel_nf

end
end Theory.KitaevCut.Accum
