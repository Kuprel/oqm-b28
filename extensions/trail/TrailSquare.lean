import TrailZero

/-!
# A uniform lower bound at one explicit length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def halfLength (n : ℕ) := (n+3)^2 / 2

def sample (α : ℝ) (n : ℕ) := law α n (2*halfLength n)

def Pass (α : ℝ) (n : ℕ) := (1/2:ℝ)^(9*(n+3)) ≤ sample α n

theorem halfLength_pos (n : ℕ) : 0 < halfLength n := by
  unfold halfLength
  have : 9 ≤ (n+3)^2 := by simpa using (Nat.pow_le_pow_left (by omega : 3 ≤ n+3) 2)
  omega

theorem half_bounds (n : ℕ) : 2*halfLength n ≤ (n+3)^2 ∧ (n+3)^2 ≤ 2*halfLength n + 1 := by
  unfold halfLength
  omega

theorem sample_zero (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hn : 3/2 ≤ ((n+3:ℕ):ℝ)*(1-2*α)^2) :
    (cost α / 24)^(n+3) ≤ ((n+3:ℕ):ℝ)^2 * sample α n := by
  have hx := rate_order ha n
  have ht := law_envelope ha n (halfLength_pos n).ne'
  rw [div_pow,mul_pow,← pow_mul,mul_comm (halfLength n) 2,ticket,Real.sq_sqrt (by
    have := (cost_mem ha).1; positivity),div_le_iff₀ (by positivity),mul_comm (law _ _ _)] at ht
  apply le_trans _ ht
  rw [show cost α / 24 = 1/4*(cost α / 6) by ring,mul_pow]
  have h0 := (cost_mem ha).1
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := pow_le_pow_left₀ (by norm_num) (rate_quarter ha hz hn) (n+3)
  rw [← pow_mul,← sq] at hh
  exact hh.trans (pow_le_pow_of_le_one hx.1 (hx.2.1.trans hx.2.2.le) (half_bounds n).1)

theorem size_bound (h : 64 ≤ N) : (N:ℝ)^2 ≤ (6/5:ℝ)^N := by
  induction N,h using Nat.le_induction with
  | base => norm_num
  | succ N h ih =>
    rw [pow_succ (6/5:ℝ),Nat.cast_succ]
    have he : (64:ℝ) ≤ N := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 6/5))
    nlinarith [sq_nonneg ((N:ℝ)-64)]

theorem window (ha : α ∈ Icc (23/50:ℝ) (47/100)) :
    α ∈ Ioo (0:ℝ) (1/2) ∧ 3/50 ≤ 1-2*α ∧ 141/2500 ≤ cost α := by
  obtain ⟨h1,h2⟩ := ha
  unfold cost
  refine ⟨⟨by linarith,by linarith⟩,by linarith,?_⟩
  nlinarith

theorem pass_of_zero (ha : α ∈ Icc (23/50:ℝ) (47/100)) (hz : densityE α = 0)
    (hn : 417 ≤ n+3) : Pass α n := by
  obtain ⟨h1,h2,h3⟩ := window ha
  have h4 : 3/2 ≤ ((n+3:ℕ):ℝ)*(1-2*α)^2 := by
    have h5 : (417:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
    exact le_trans (by norm_num : (3/2:ℝ) ≤ 417*(3/50)^2)
      (mul_le_mul h5 (pow_le_pow_left₀ (by norm_num) h2 2) (by positivity) (by positivity))
  unfold Pass
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+3:ℕ):ℝ)^2)
  apply le_trans _ (sample_zero h1 hz h4)
  rw [pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (size_bound (N := n+3) (by omega)) (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h3]) _

end
end Theory.KitaevPauli.Ring.Trail
