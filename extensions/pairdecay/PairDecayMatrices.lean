import PairDecayCircle

/-!
# The cut walk with a complex mark weight
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {θ : ℝ}
open scoped Real
variable {u : Vec n}
abbrev CMat (n : ℕ) := Matrix (Cube n) (Cube n) ℂ
abbrev CVec (n : ℕ) := Cube n → ℂ

def plain (n : ℕ) (t : ℝ) := Drift.step n t (signed n t)
def bare (n : ℕ) (t : ℝ) (i j : Cube n) := (growth n t)⁻¹ * (natural n i j:ℝ)
def weighted (n : ℕ) (t : ℝ) (i j : Cube n) :=
  (growth n t)⁻¹ * (t * (PinRow.marked n i j:ℝ))

def phase (n : ℕ) (t θ : ℝ) : CMat n := fun i j =>
  mix (bare n t i j) (weighted n t i j) θ

def select (n : ℕ) (t θ : ℝ) : CMat n := fun i j =>
  (((growth n t)⁻¹ * (t * (2 * (copies n i j:ℝ)))):ℝ) * (ray θ : ℂ)

theorem split_plain (t : ℝ) (i j : Cube n) :
    plain n t i j = bare n t i j + weighted n t i j := by
  unfold plain Drift.step
  rw [split_walk,Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_add]
  rfl

theorem phase_control (ht : 0 < t) (n : ℕ) (θ : ℝ) :
    Controls (plain n t) (phase n t θ) := by
  intro i j
  have hg := growth_pos ht n
  rw [split_plain]
  apply mix_bound
  · unfold bare; positivity
  unfold weighted; positivity

theorem select_control (ht : 0 < t) (n : ℕ) (θ : ℝ) :
    Controls (plain n t) (select n t θ) := by
  intro i j
  have hg := growth_pos ht n
  have hc : 2 * (copies n i j : ℝ) ≤ (PinRow.marked n i j:ℝ) := by
    change 2 * realOf (copies n) i j ≤ realOf (PinRow.marked n) i j
    rw [read_copies,paint_split,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,transpose_apply]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (forward_nonneg n j i)) (by norm_num)
  rw [select,norm_mul,ray_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    split_plain]
  exact le_add_of_nonneg_of_le (by unfold bare; positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc ht.le) (by positivity))

theorem phase_loss (hn : 0 < n) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, |θ| ≤ π →
      ‖phase n t θ (vac n) (vac n)‖ + δ*θ^2 ≤ plain n t (vac n) (vac n) := by
  have hg := growth_pos ht n
  have ha : 0 < bare n t (vac n) (vac n) := by
    unfold bare natural
    rw [Matrix.add_apply,Matrix.one_apply_eq]
    positivity
  have hb : 0 < weighted n t (vac n) (vac n) := by
    have hm := PinRow.marked_pos hn
    unfold weighted
    positivity
  rw [split_plain]
  exact drop ha hb

theorem plain_ready (ht : 0 < t) (hu : Good (D t n) u (signed n t)) :
    plain n t *ᵥ u = u ∧ ∀ᶠ l : ℕ in atTop, ∀ i, 0 < ((plain n t)^l) i (vac n) := by
  have he := hu.pos (site ht n).neg (site ht n).conn
  refine ⟨(stay_iff (radius_nonneg ht hu)).mpr (layer_mode ht hu),
    eventually_all.mpr fun i => ?_⟩
  have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (step_limit ht hu) i) (vac n)
  exact hh.eventually (Ioi_mem_nhds (show 0 < project u i (vac n) from
    mul_pos (he i) (he (vac n))))

end
end Theory.KitaevCut.PairDecay
