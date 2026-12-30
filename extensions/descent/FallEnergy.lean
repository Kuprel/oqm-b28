import SpliceInterval
import CutDirection

/-!
# The response of a finite cut to a change of coupling

Use the signed charge with one pin. Its squared minimum, divided by
the number of sites, has a supporting parabola at every coupling.
The same calculation works with an error for a trial vector.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Descent
open Splice _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

def level (t : ℝ) (n : ℕ) : ℝ := (t * signal t n)^2 / ((n:ℝ)+1)

def limit (t : ℝ) : ℝ := (t * (√(2*bulk t)/(t/(2+t))))^2

def cost (t : ℝ) (u : Cube n → ℝ) : ℝ := q (arm t n) u / ((n:ℝ)+1)

def response (t : ℝ) (u : Cube n → ℝ) : ℝ :=
  2 * ((arm t n *ᵥ u) ⬝ᵥ (direction n *ᵥ u)) / ((n:ℝ)+1)

theorem level_limit (ht : 0 < t) :
    Tendsto (level t) atTop (𝓝 (limit t)) := by
  have h := ((tendsto_const_nhds (x := t)).mul (signal_limit ht)).pow 2
  refine h.congr' (Eventually.of_forall fun j => ?_)
  rw [← mul_div_assoc,div_pow,Real.sq_sqrt (by positivity),level]

theorem limit_zero_iff (ht : 0 < t) : limit t = 0 ↔ bulk t = 0 := by
  have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have hb : 0 ≤ 2*bulk t := mul_nonneg (by norm_num) (density_nonneg ha)
  have hc : 0 < t/(2+t) := by positivity
  rw [limit,mul_pow,div_pow,Real.sq_sqrt hb]
  simp [ht.ne', hc.ne']

theorem supporting {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) (x y : ℝ) :
    cost x u = cost y u + (x-y)*response y u + (x-y)^2 := by
  have ha : arm x n = arm y n + (x-y) • direction n := by
    rw [arm,arm,affine x y]
    abel
  have hh := direction_norm u
  rw [q,hu,mul_one] at hh
  rw [cost,cost,response,q,q,ha,add_mulVec,smul_mulVec]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,hh]
  rw [dotProduct_comm (direction n *ᵥ u) (arm y n *ᵥ u)]
  have hp : 0 < (n:ℝ)+1 := by positivity
  field_simp
  ring

theorem level_le (ht : 0 < t) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) : level t n ≤ cost t u := by
  obtain ⟨v,s,hv⟩ := exists_arm ht n
  have hb := hv.least u
  rw [hu,mul_one,signed_signal ht hv] at hb
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem realized (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (arm t n) u s) :
    cost t u = level t n := by
  rw [cost,q,hu.eig,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hu.unit,
    level,← signed_signal ht hu]
  ring

theorem response_of_good {u : Cube n → ℝ} (hu : Good (arm t n) u s) :
    response t u = 2*s*(u ⬝ᵥ (direction n *ᵥ u)) / ((n:ℝ)+1) := by
  rw [response,hu.eig,smul_dotProduct,smul_eq_mul,← mul_assoc]

theorem trial_change (hx : 0 < x) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) (y : ℝ) :
    level x n ≤ cost y u + (x-y)*response y u + (x-y)^2 := by
  rw [← supporting hu]
  exact level_le hx hu

theorem ground_change (hx : 0 < x) (hy : 0 < y) {u : Cube n → ℝ}
    (hu : Good (arm y n) u s) :
    level x n ≤ level y n + (x-y)*response y u + (x-y)^2 := by
  rw [← realized hy hu]
  exact trial_change hx hu.unit _

end
end Theory.KitaevCut.Descent
