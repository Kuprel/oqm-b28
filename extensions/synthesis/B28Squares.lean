import B28Failure

/-!
# The quarter estimate as a criterion along square sizes

On a return to positive density, every sufficiently large square size has
total energy greater than three quarters. Even one such size forces at
least one omission per square root of the number of sites. The two
integer conditions below use no unknown value of the first zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Theory.B28
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevPauli
open KitaevPauli.Ring KitaevBlock
open scoped Topology
noncomputable section

variable {p x E : ℝ} {m d N : ℕ}

def sparse : Prop := ∀ d : ℕ, 0 < d → ∃ m ≥ d, d * Probe.missing m < m

def obstruction : Prop := ∃ d : ℕ, 0 < d ∧ ∀ m ≥ d, m ≤ d * Probe.missing m

theorem sparse_iff : sparse ↔ ¬ obstruction := by
  unfold sparse obstruction
  push Not
  exact Iff.rfl

theorem square_forces (hp : PathGap.FirstZero p) (hx : x ∈ Icc p (1/2:ℝ))
    (hd : 2 ≤ d) (he : 3/4 ≤ ringE x (d^2 - 3)) (hm : d ≤ m) :
    m ≤ d * Probe.missing m := by
  have h : 3 ≤ d^2 := by nlinarith
  refine failures hp hx (by omega) (ring_ground x (d^2-3)) (by omega : 0 < d) ?_ hm
  rw [Nat.sub_add_cancel h,Nat.cast_pow]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (d:ℝ))]

theorem square_cost (hp : PathGap.FirstZero p) (hx : x ∈ Icc p (1/2:ℝ))
    (hd : 2 ≤ d) (hm : d ≤ m) (hc : d * Probe.missing m < m) :
    ringE x (d^2 - 3) < 3/4 := lt_of_not_ge fun h =>
  (not_lt_of_ge (square_forces hp hx hd h hm)) hc

theorem square_large (hx : x ∈ Icc 0 (1/2:ℝ)) (he : 0 < densityE x) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d ≥ d₀, 3/4 < ringE x (d^2 - 3) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / densityE x)
  refine ⟨max 2 n,le_max_left _ _,fun d hd => ?_⟩
  have h2 := (le_max_left 2 n).trans hd
  have h3 : 3 ≤ d^2 := by nlinarith
  have h4 : (n:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (show n ≤ d^2 from (le_max_right 2 n).trans (hd.trans (by nlinarith)))
  have h5 := (div_lt_iff₀ he).mp (hn.trans_le h4)
  have h6 := (abs_le.mp (Tilt.quarter (d^2-3) hx)).1
  rw [Nat.sub_add_cancel h3,Nat.cast_pow] at h6
  linarith only [h5,h6]

/-- The same return would be visible both in the spectrum of one ring
and in the subsequent rows of the combinatorial test. -/
theorem return_consequence (hp : PathGap.FirstZero p) (hx : x ∈ Icc p (1/2:ℝ))
    (he : 0 < densityE x) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ (∀ d ≥ d₀, 3/4 < ringE x (d^2 - 3)) ∧
      ∀ m ≥ d₀, m ≤ d₀ * Probe.missing m := by
  obtain ⟨d,hd,h⟩ := square_large ⟨hp.1.1.1.trans hx.1,hx.2⟩ he
  exact ⟨d,hd,h,fun _ hm => square_forces hp hx hd (h d le_rfl).le hm⟩

theorem sparse_of_interval (hp : PathGap.FirstZero p) (h : PathGap.Interval p) : sparse :=
  (Probe.integer_criterion hp
    (by linarith only [SpinRise.covered.zero_gt hp.1.1.1 hp.1.2])).mp h

theorem interval_of_sparse (hp : PathGap.FirstZero p) (hc : sparse) : PathGap.Interval p := by
  intro x hx
  by_contra hn
  have he := (density_nonneg (α := x) ⟨hp.1.1.1.trans hx.1,hx.2⟩).lt_of_ne (Ne.symm hn)
  obtain ⟨d,hd,_,hm⟩ := return_consequence hp hx he
  exact sparse_iff.mp hc ⟨d,by omega,hm⟩

theorem square_criterion (hp : PathGap.FirstZero p) :
    sparse ↔ ∀ x ∈ Icc p (1/2:ℝ), ∀ d : ℕ, 2 ≤ d → ringE x (d^2-3) < 3/4 := by
  constructor
  · intro hc x hx d hd
    obtain ⟨m,hm,h⟩ := hc d (by omega)
    exact square_cost hp hx hd hm h
  · intro h
    apply sparse_of_interval hp
    intro x hx
    by_contra hn
    have he := (density_nonneg (α := x) ⟨hp.1.1.1.trans hx.1,hx.2⟩).lt_of_ne (Ne.symm hn)
    obtain ⟨d,hd,hg,_⟩ := return_consequence hp hx he
    exact (not_lt_of_ge (hg d le_rfl).le) (h x hx d hd)

end
end Theory.B28
