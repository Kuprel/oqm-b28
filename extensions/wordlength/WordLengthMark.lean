import WordLengthDot

/-! Write the signed bond as a prefix sign and a single flip. -/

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

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

def mark (n i : ℕ) : V n →ₗ[ℝ] V n where
  toFun x z := parity n i z * x z
  map_add' x y := by ext; simp [mul_add]
  map_smul' a x := by ext; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul];ring

def push (n i : ℕ) : V n →ₗ[ℝ] V n where
  toFun := X i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mark_at (i : ℕ) (x : V n) (z : Cube n) : mark n i x z = parity n i z * x z := rfl
theorem push_at (i : ℕ) (x : V n) : push n i x = X i x := rfl

theorem mark_dot (i : ℕ) (x y : V n) : mark n i x ⬝ᵥ y = x ⬝ᵥ mark n i y := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mark_at,mark_at]
  ring

theorem flip_bond (i : ℕ) (x : V n) :
    skip n i *ᵥ x = mark n i (X (i+1) x) := by
  induction n generalizing i with
  | zero =>
    rw [skip,one_mulVec]
    funext z
    change x z = 1 * x z
    rw [one_mul]
  | succ n ih =>
    cases i with
    | zero =>
      apply by_parts
      · rw [skip_start_lo,T_act]
        funext z
        change X 0 (lo x) z = 1 * X 0 (lo x) z
        rw [one_mul]
      · rw [skip_start_hi,T_act]
        funext z
        change X 0 (hi x) z = 1 * X 0 (hi x) z
        rw [one_mul]
    | succ i =>
      apply by_parts
      · rw [skip_lo,ih];rfl
      · rw [skip_hi,ih]
        funext z
        change -(parity n i z * X (i+1) (hi x) z) = -parity n i z * X (i+1) (hi x) z
        rw [neg_mul]

theorem left_seed (n i : ℕ) : mark n i (seed n false) = seed n false := by
  funext z
  rw [mark_at]
  by_cases e : z = vac n
  · rw [e,parity_vac,one_mul]
  · simp [seed,AnchorPower.start,e]

theorem right_seed (n i : ℕ) : push n i (seed n true) = seed n true := rfl

theorem initial (n : ℕ) (b : Bool) : Both (seed n b) := by
  have h : P0 (seed n false) := by
    intro z
    simp [seed,AnchorPower.start,Pi.single_apply]
    split <;> norm_num
  have k : P0 (seed n true) := by intro z;simp [seed]
  have eq : F (seed n false) = seed n true := by
    change PartialBasis.had n *ᵥ Pi.single (vac n) (1:ℝ) = _
    rw [mulVec_single_one,← had_symm n]
    funext z
    exact AnchorAngle.had_vacuum n z
  cases b with
  | false => exact ⟨h,covered (by rw [eq];exact k)⟩
  | true =>
    refine ⟨k,covered ?_⟩
    rw [← eq,FF]
    intro z
    rw [Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (by positivity) (h z)

end
end Theory.KitaevCut.WordLength
