import AccumReturn

/-!
# Centering the walk at any signed ground value
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

def lead (n : ℕ) (t s : ℝ) := 1 + radius n t s
def step (n : ℕ) (t s : ℝ) := (lead n t s)⁻¹ • walk n t
def centered (n : ℕ) (t s : ℝ) := D t n - s • (1 : Mat n)
def distinguished (n : ℕ) (t s : ℝ) := (lead n t s)⁻¹ • ((4:ℝ) • forward n)

theorem lead_pos (ht : 0 < t) (hu : Good (D t n) u s) : 0 < lead n t s :=
  add_pos_of_pos_of_nonneg one_pos (radius_nonneg ht hu)

theorem killed (hu : Good (D t n) u s) : centered n t s * project u = 0 := by
  rw [project,mul_vecMulVec,centered,sub_mulVec,smul_mulVec,one_mulVec,hu.eig,sub_self]
  ext
  simp

theorem fixed (ht : 0 < t) (hu : Good (D t n) u s) : step n t s * project u = project u := by
  rw [project,mul_vecMulVec,(show step n t s = stay (layer n t) (radius n t s) from rfl),
    (stay_iff (radius_nonneg ht hu)).mpr (layer_mode ht hu)]

theorem even_step (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => step n t s ^ (2*k)) atTop (𝓝 (project u)) := by
  have hc := radius_nonneg ht hu
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h := tendsto_even (hu.pos (site ht n).neg (site ht n).conn)
    (stay_nonneg (layer_nonneg ht.le) hc) (stay_symm (layer_symm ht n) _)
    ((stay_iff hc).mpr (layer_mode ht hu)) (Pi.single j 1)
  rw [end_projection ht hu,← project_act] at h
  simp only [mulVec_single_one] at h
  exact tendsto_pi_nhds.mp h i

theorem step_limit (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => step n t s ^ k) atTop (𝓝 (project u)) := by
  apply join_halves (even_step ht hu)
  have h := (even_step ht hu).const_mul (step n t s)
  simpa only [pow_succ',fixed ht hu] using h

theorem decay (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => (k:ℝ) * ‖centered n t s * step n t s ^ k‖) atTop (𝓝 0) := by
  have h := (step_limit ht hu).sub_const (project u)
  rw [sub_self] at h
  apply product_rate (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) _
    (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro i j
  have hp : step n t s ^ i * project u = project u := by
    induction i with
    | zero => rw [pow_zero,one_mul]
    | succ i ih => rw [pow_succ',Matrix.mul_assoc,ih,fixed ht hu]
  have h1 := norm_mul_le (centered n t s * step n t s ^ i) (step n t s ^ j - project u)
  rwa [mul_sub,Matrix.mul_assoc,Matrix.mul_assoc,hp,killed hu,sub_zero,← pow_add] at h1

end
end Theory.KitaevCut.Drift
