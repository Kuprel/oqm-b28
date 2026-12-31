import SusceptibilityComparison

/-!
# A second positive resolvent

The strength of the first pair can be increased by up to 1 + 2t.
The lower estimate uses monotonicity in the first coefficient of
the signed charge. Its proof works at every chain length.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def offset (t a : ℝ) := a*(2+t+a/4)

def stronger (t a : ℝ) (n : ℕ) := mass t n - a • J (n+1)

def modified (t a : ℝ) (n : ℕ) := arm t (n+1) + (2+a/2) • T (n+1)

theorem modified_tr (ht : 0 < t) (n : ℕ) :
    (modified t a n)ᵀ = modified t a n := by
  rw [modified,transpose_add,(endpoint ht n).dsym,transpose_smul,(endpoint ht n).tsym]

theorem modified_ground (ht : 0 < t) (n : ℕ) :
    modified t a n *ᵥ u t n = value t n • u t n + (2+a/2) • source t n := by
  rw [modified,add_mulVec,(ground ht n).eig,smul_mulVec]; rfl

theorem stronger_eq (ht : 0 < t) (n : ℕ) :
    stronger t a n = modified t a n * modified t a n -
      (value t n ^ 2 + offset t a) • 1 := by
  have h := endpoint ht n
  have e : modified t a n * modified t a n =
      arm t (n+1) * arm t (n+1) +
      (2+a/2) • (arm t (n+1) * T (n+1) + T (n+1) * arm t (n+1)) +
      (2+a/2)^2 • (T (n+1) * T (n+1)) := by
    rw [modified]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    module
  rw [e,h.anti,h.tsq,stronger,mass,shifted,offset]
  module

theorem stronger_tr (ht : 0 < t) (n : ℕ) :
    (stronger t a n)ᵀ = stronger t a n := by
  rw [stronger,transpose_sub,mass_tr ht,transpose_smul,pair_tr]

theorem raised_low (ht : 0 < t) (n : ℕ) :
    Lower (shifted t n + (2*t+1) • (1 : Mat (n+1)) - (2:ℝ) • J (n+1)) 0 := by
  have he : insertSite t (t+1) n * insertSite t (t+1) n =
      arm t (n+1) * arm t (n+1) + (2*t+1) • (1 : Mat (n+1)) - (2:ℝ) • J (n+1) := by
    rw [vary ht t (t+1),insert_end ht,show t+1-t = 1 by ring,one_smul]
    have h := (endpoint ht n).anti
    rw [show (arm t (n+1) + T (n+1)) * (arm t (n+1) + T (n+1)) =
          arm t (n+1) * arm t (n+1) + (arm t (n+1) * T (n+1) +
            T (n+1) * arm t (n+1)) + T (n+1) * T (n+1) by
          simp only [add_mul,mul_add];module, h,(endpoint ht n).tsq]
    module
  intro v
  have h := (state_good ht (show 0 ≤ t+1 by positivity) n).least v
  rw [q_eq (insert_symm ht (t+1) n),he] at h
  have k : value t n ^ 2 ≤ signed t (t+1) n ^ 2 :=
    inserted_mono ht ht.le (by linarith) n
  rw [shifted]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right k (dot_self_nonneg v)]

theorem stronger_low (ht : 0 < t) (ha : 0 ≤ a) (n : ℕ) :
    Lower (stronger t a n) (1+2*t-a) := by
  intro v
  have h := raised_low ht n v
  rw [stronger,mass]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left ((endpoint ht n).jle v)
    (show 0 ≤ 2+a by positivity)]

theorem stronger_neg (ht : 0 < t) (ha : 0 ≤ a) (n : ℕ) : Neg (stronger t a n) := by
  intro i j h
  rw [stronger,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact sub_nonpos.mpr ((mass_neg ht n i j h).trans
    (mul_nonneg (by positivity) ((endpoint ht n).jpos i j)))

end
end Theory.KitaevCut.Amplified
