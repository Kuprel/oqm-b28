import PropagationGap
import TurnBounds

/-!
# Two formulas for the change in one-pin ground energy
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- Successive differences of the vacuum signal. -/
def inc (t : ℝ) (n : ℕ) := signal t (n+1) - signal t n

/-- The increment in the squared charge, in units of the squared field. -/
def gain (t : ℝ) (n : ℕ) := signal t (n+1)^2 - signal t n^2

theorem inc_pos (ht : 0 < t) (n : ℕ) : 0 < inc t n :=
  sub_pos.mpr (signal_strict ht (Nat.lt_succ_self n))

theorem factor (t : ℝ) (n : ℕ) :
    gain t n = inc t n * (signal t (n+1) + signal t n) := by
  unfold gain inc
  ring

theorem gain_pos (ht : 0 < t) (n : ℕ) : 0 < gain t n := by
  rw [factor]
  exact mul_pos (inc_pos ht n) (by linarith [signal_ge ht (n+1),signal_ge ht n])

theorem energy (t : ℝ) (n : ℕ) :
    t^2 * gain t n = total t (n+1) - total t n := by
  unfold total gain
  ring

variable {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}

theorem overlaps (ht : 0 < t) (hu : Good (arm t n) u s)
    (hv : Good (arm t (n+1)) v r) : 0 < u ⬝ᵥ first v ∧ 0 < u ⬝ᵥ second v := by
  have hp := arm_positive ht hu
  have hq := arm_positive ht hv
  exact ⟨sum_pos (fun i _ => mul_pos (hp i) (hq (Sum.inl i))) univ_nonempty,
    sum_pos (fun i _ => mul_pos (hp i) (hq (Sum.inr i))) univ_nonempty⟩

theorem inc_eq (ht : 0 < t) (hu : Good (arm t n) u s)
    (hv : Good (arm t (n+1)) v r) :
    inc t n = (u ⬝ᵥ second v) / (u ⬝ᵥ first v) := by
  apply (eq_div_iff (overlaps ht hu hv).1.ne').mpr
  apply mul_left_cancel₀ ht.ne'
  rw [← growth ht hu hv,← mul_assoc,inc,mul_sub,← signed_signal ht hu,← signed_signal ht hv]

theorem bottom (hv : Good (arm t (n+1)) v r) :
    arm t n *ᵥ second v + (2:ℝ) • (T n *ᵥ second v)
      = t • first v - r • second v := by
  have a : second (arm t (n+1) *ᵥ v) = t • first v +
      (-(arm t n *ᵥ second v) - (2:ℝ) • (T n *ᵥ second v)) := by
    rw [arm_succ,P]
    erw [fromBlocks_mulVec]
    simp only [one_mul,smul_mulVec,one_mulVec,sub_mulVec,neg_mulVec]
    rfl
  rw [hv.eig] at a
  change r • second v = _ at a
  rw [a]
  abel

theorem bottom_pair (ht : 0 < t) (hu : Good (arm t n) u s)
    (hv : Good (arm t (n+1)) v r) :
    (r+s)*(u ⬝ᵥ second v) + 2*(u ⬝ᵥ (T n *ᵥ second v)) = t*(u ⬝ᵥ first v) := by
  obtain ⟨_,h⟩ := has_site ht n
  have e := congrArg (fun z => u ⬝ᵥ z) (bottom hv)
  rw [dotProduct_add,symm_dot h.dsym,hu.eig,smul_dotProduct,dotProduct_smul,
    dotProduct_sub,dotProduct_smul,dotProduct_smul] at e
  simp only [smul_eq_mul] at e
  linarith

theorem gain_eq (ht : 0 < t) (hu : Good (arm t n) u s)
    (hv : Good (arm t (n+1)) v r) :
    gain t n = 1 - 2*(u ⬝ᵥ (T n *ᵥ second v)) / (t * (u ⬝ᵥ first v)) := by
  have hp := (overlaps ht hu hv).1
  have e := bottom_pair ht hu hv
  rw [signed_signal ht hu,signed_signal ht hv] at e
  rw [factor,inc_eq ht hu hv]
  field_simp
  linarith only [e]

end
end Theory.KitaevCut.StepGain
