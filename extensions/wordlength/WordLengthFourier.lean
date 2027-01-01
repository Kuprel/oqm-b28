import WordLengthBits

/-! Under the ordinary Walsh transform, a bit flip becomes a sign. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords PartialBasis
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

def X (i : ℕ) (v : V n) : V n := fun a => v (toggle n i a)
def Z (i : ℕ) (v : V n) : V n := fun a => spin n i a * v a
def F (v : V n) : V n := PartialBasis.had n *ᵥ v

theorem X_lo (i : ℕ) (v : V (n+1)) : lo (X (i+1) v) = X i (lo v) := rfl
theorem X_hi (i : ℕ) (v : V (n+1)) : hi (X (i+1) v) = X i (hi v) := rfl
theorem X_left (v : V (n+1)) : lo (X 0 v) = hi v := rfl
theorem X_right (v : V (n+1)) : hi (X 0 v) = lo v := rfl

theorem ZZ (i : ℕ) (v : V n) : Z i (Z i v) = v := by
  funext x
  rcases spin_pm i x with h|h <;> simp [Z,h]

theorem XX (i : ℕ) (v : V n) : X i (X i v) = v := by
  funext x
  exact congrArg v (twice i x)

theorem XX' (i j : ℕ) (v : V n) : X i (X j v) = X j (X i v) := by
  funext x
  exact congrArg v (WordLength.exchange j i x)

theorem XZ (h : i ≠ j) (v : V n) : X j (Z i v) = Z i (X j v) := by
  funext x
  simp only [X,Z,same_bit h]

theorem F_lo (v : V (n+1)) : lo (F v) = F (lo v) + F (hi v) :=
  funext fun i => (AnchorAngle.act n v i).1

theorem F_hi (v : V (n+1)) : hi (F v) = F (lo v) - F (hi v) :=
  funext fun i => (AnchorAngle.act n v i).2

theorem FX (i : ℕ) (u : V n) : F (X i u) = Z i (F u) := by
  induction n generalizing i with
  | zero =>
    funext z
    change F u z = 1 * F u z
    rw [one_mul]
  | succ n ih =>
    cases i with
    | zero =>
      apply by_parts
      · rw [F_lo,X_left,X_right]
        funext z
        change _ = 1 * lo (F u) z
        rw [F_lo,one_mul,add_comm]
      · rw [F_hi,X_left,X_right]
        funext z
        change _ = (-1) * hi (F u) z
        rw [F_hi,neg_one_mul]
        simp only [Pi.sub_apply]
        ring
    | succ i =>
      apply by_parts
      · rw [F_lo,X_lo,X_hi,ih,ih]
        funext z
        change _ = spin n i z * lo (F u) z
        simp only [F_lo,Pi.add_apply,mul_add,Z]
      · rw [F_hi,X_lo,X_hi,ih,ih]
        funext z
        change _ = spin n i z * hi (F u) z
        simp only [F_hi,Pi.sub_apply,mul_sub,Z]

theorem had_symm (n : ℕ) : (PartialBasis.had n)ᵀ = PartialBasis.had n := by
  induction n with
  | zero => simp [PartialBasis.had]
  | succ n ih =>
    erw [PartialBasis.had,fromBlocks_transpose,transpose_neg,ih]

theorem FF (u : V n) : F (F u) = ((2:ℝ)^n) • u := by
  rw [F,F,mulVec_mulVec]
  have e := had_square n
  rw [had_symm] at e
  rw [e,smul_mulVec,one_mulVec]

theorem FZ (i : ℕ) (u : V n) : F (Z i u) = X i (F u) := by
  have h := congrArg F (FX i (F u))
  rw [FF,FF] at h
  unfold Z at h
  funext x
  apply mul_left_cancel₀ (pow_ne_zero n (two_ne_zero : (2:ℝ) ≠ 0))
  have hh := congrFun h x
  have hz : (fun a => spin n i a * (((2:ℝ)^n) • u) a) = ((2:ℝ)^n) • Z i u := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,Z]; ring
  rw [hz] at hh
  simp only [F,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hh
  exact hh.symm

theorem F_dot (u v : V n) : F u ⬝ᵥ F v = (2:ℝ)^n * (u ⬝ᵥ v) := by
  rw [F,F,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,had_square,
    smul_mulVec,one_mulVec,smul_dotProduct,smul_eq_mul]

end
end Theory.KitaevCut.WordLength
