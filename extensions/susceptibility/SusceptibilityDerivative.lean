import SusceptibilityContinuity

/-!
# The right derivative of the lower component

The square equation gives a remainder bounded by r times a unit vector.
The calculation keeps the length fixed throughout this limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def first (t r : ℝ) (n : ℕ) := partL (state t r (n+1))
def second (t r : ℝ) (n : ℕ) := partR (state t r (n+1))
def remainder (t r : ℝ) (n : ℕ) :=
  (inserted t r (n+1) - (value t n ^ 2 + r^2)) / r

theorem first_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => first t r n) (𝓝[>] (0:ℝ)) (𝓝 (u t n)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (tendsto_pi_nhds.mp (state_limit ht n)) (Sum.inl i)

theorem second_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => second t r n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (tendsto_pi_nhds.mp (state_limit ht n)) (Sum.inr i)

theorem remainder_range (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    remainder t r n ∈ Icc (-r) 0 := by
  obtain ⟨a,b⟩ := inserted_range ht hr.le n
  exact ⟨(le_div_iff₀ hr).mpr (by linarith only [a]),
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) hr.le⟩

theorem remainder_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => remainder t r n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have a := right_zero.neg
  rw [neg_zero] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
    (right_side.mono fun _ hr => (remainder_range ht hr n).1)
    (right_side.mono fun _ hr => (remainder_range ht hr n).2)

theorem second_mass (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    mass t n *ᵥ (r⁻¹ • second t r n) =
      (2:ℝ) • (T (n+1) *ᵥ first t r n) + remainder t r n • second t r n := by
  have a := partR_sq (r := r) ht (state t r (n+1))
  rw [(state_good ht hr.le _).sq] at a
  change inserted t r (n+1) • second t r n =
    mass t n *ᵥ second t r n + (value t n ^ 2 + r^2) • second t r n -
      (2*r) • (T (n+1) *ᵥ first t r n) at a
  have b : mass t n *ᵥ second t r n =
      (2*r) • (T (n+1) *ᵥ first t r n) +
        (inserted t r (n+1) - (value t n ^ 2 + r^2)) • second t r n := by
    rw [sub_smul,a]
    abel
  rw [mulVec_smul,b,smul_add,smul_smul,smul_smul,
    show r⁻¹*(2*r) = 2 by field_simp, remainder,div_eq_inv_mul]

theorem second_derivative (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => r⁻¹ • second t r n) (𝓝[>] (0:ℝ)) (𝓝 (response t n)) := by
  have h := ((tendsto_const_nhds (x := (2:ℝ))).smul
    (mulVec_limit (tendsto_const_nhds (x := T (n+1))) (first_limit ht n))).add
      ((remainder_limit ht n).smul (second_limit ht n))
  rw [zero_smul,add_zero] at h
  refine (mulVec_limit (tendsto_const_nhds (x := (mass t n)⁻¹)) h).congr' ?_
  filter_upwards [right_side] with r hr
  rw [← second_mass ht hr,mulVec_mulVec,
    nonsing_inv_mul _ (invertible (mass_low ht n) (by positivity)),one_mulVec]

end
end Theory.KitaevCut.Susceptibility
