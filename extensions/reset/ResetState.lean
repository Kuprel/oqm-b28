import ResetPair

/-!
# Energy and the mean on a positive ground line
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def loss (α : ℝ) (n : ℕ) :=
  ((1 + parameter α)/parameter α)^2 * (1 - root α n)

def limitLoss (α : ℝ) := ((1 + parameter α)/parameter α)^2 * (2*densityE α)

def value (α : ℝ) (n : ℕ) := 1 + parameter α - parameter α * loss α n

def Mode (α : ℝ) (u : Vec n) : Prop :=
  (∀ x, 0 < u x) ∧
    kernel (parameter α) n *ᵥ u = (factor (parameter α) n * root α n) • u

theorem mode_exists (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Vec n, Mode α u := eigen ha n

theorem loss_nonneg (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : 0 ≤ loss α n :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (root_le_one ha n))

theorem loss_limit (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (loss α) atTop (𝓝 (limitLoss α)) := by
  have h := (ring_limit (Ioo_subset_Icc_self ha)).const_mul (2:ℝ)
  apply Tendsto.congr' _ (h.const_mul (((1 + parameter α)/parameter α)^2))
  filter_upwards with n
  simp only [loss,root,sub_sub_cancel,mul_div_assoc]

theorem limitLoss_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    limitLoss α = 2*densityE α / (1-2*α)^2 := by
  have h := ha.1
  have hx : 0 < 1-2*α := by linarith [ha.2]
  unfold limitLoss parameter
  field_simp
  ring

theorem value_limit (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (value α) atTop (𝓝 (1 + parameter α - parameter α * limitLoss α)) :=
  tendsto_const_nhds.sub ((loss_limit ha).const_mul _)

theorem factor_value (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    factor (parameter α) n * root α n =
    size n * (1 + parameter α + parameter α * value α n) := by
  have hp := parameter_pos ha
  unfold value loss factor size
  field_simp
  ring

theorem mean_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) {u : Vec n} (hu : Mode α u) :
    mean u = value α n := by
  have h := congrArg (fun x => flat n ⬝ᵥ x) hu.2
  simp only [split_walk (parameter α) u,dotProduct_add,dotProduct_smul,smul_eq_mul,ordinary_invariant,
    factor_value ha] at h
  have hp := parameter_pos ha
  have hn := size_pos n
  have hq := dot_pos (show ∀ x, 0 < flat n x from fun _ => zero_lt_one) hu.1
  unfold mean pair
  rw [div_eq_iff (mul_pos hn hq).ne']
  apply mul_left_cancel₀ hp.ne'
  linarith only [h]

end
end Theory.KitaevPauli.Ring.Reset
