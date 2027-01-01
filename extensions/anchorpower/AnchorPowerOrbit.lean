import AnchorPowerEnergy

/-! The normalized powers of the shifted square started at the empty configuration. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorPower
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorAngle

def start (n : ℕ) : V n := Pi.single (vac n) 1

def orbit (t : ℝ) (n : ℕ) (j : ℕ) :=
  ((shift t n)⁻¹ ^ j) • ((step t n ^ j) *ᵥ start n)

theorem first (t : ℝ) (n : ℕ) : orbit t n 0 = start n := by simp [orbit]

theorem next (t : ℝ) (n j : ℕ) : orbit t n (j+1) = advance t n (orbit t n j) := by
  rw [orbit,advance,orbit,pow_succ',pow_succ',← mulVec_mulVec,mulVec_smul,smul_smul]

theorem overlap (ht : 0 < t) (hu : Good (D t n) u 0) (j : ℕ) :
    u ⬝ᵥ orbit t n j = u (vac n) := by
  induction j with
  | zero => simp [first,start]
  | succ j ih => rw [next, fixed ht hu, ih]

def size (t : ℝ) (n j : ℕ) := orbit t n j ⬝ᵥ orbit t n j

theorem decreasing (ht : 0 < t) (n : ℕ) : Antitone (size t n) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold size
  rw [next]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (show 0 ≤ q (D t n) (orbit t n j) from dot_self_nonneg _))).trans (descent ht _)

theorem at_most_one (ht : 0 < t) (n j : ℕ) : size t n j ≤ 1 := by
  have h := decreasing ht n (Nat.zero_le j)
  simpa [size,first,start] using h

end
end Theory.KitaevCut.AnchorPower
