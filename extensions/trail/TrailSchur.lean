import TrailOrbit

/-!
# A sharp bound on the difference of the two exponential rates
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def link (α : ℝ) (w : Vec n) := singles n ⬝ᵥ Hit.step α w

theorem link_flip (α : ℝ) (w : Vec n) : w ⬝ᵥ Hit.step α (singles n) = link α w := by
  rw [link,step_swap α (singles n),dotProduct_comm]

theorem split_form (ha : α ∈ Ioo (0:ℝ) (1/2)) {w : Vec n} (hw : mask w = w) (a : ℝ) :
    2*a*link α w + w ⬝ᵥ Hit.step α w ≤ (2*α)^2*a^2 + w ⬝ᵥ w := by
  have hh := single_form ha hw a
  rw [step_add,step_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    single_eval ha,dotProduct_add,dotProduct_smul,link_flip] at hh
  simp only [smul_eq_mul] at hh
  unfold link at *
  linarith only [hh]

theorem schwarz (ha : α ∈ Ioo (0:ℝ) (1/2)) {w : Vec n} (hw : mask w = w) :
    link α w ^ 2 ≤ (2*α)^2 * (w ⬝ᵥ w - w ⬝ᵥ Hit.step α w) := by
  have hh := split_form ha hw (link α w / (2*α)^2)
  have := ha.1
  field_simp at hh
  linarith only [hh]

theorem link_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) {w : Vec n} (hw : mask w = w)
    (he : Hit.step α (singles n + w) = root α n • (singles n + w)) :
    link α w = ((n+3:ℕ):ℝ)*(root α n - (1-(1-2*α)^2)) + (2*α)^2 ∧
    link α w + w ⬝ᵥ Hit.step α w = root α n * (w ⬝ᵥ w) := by
  have h := congrArg (fun y => singles n ⬝ᵥ y) he
  have g := congrArg (fun y => w ⬝ᵥ y) he
  simp only [step_add,dotProduct_add,single_eval ha,dotProduct_smul,orthogonal hw,
    single_norm,smul_eq_mul] at h
  simp only [step_add,dotProduct_add,link_flip,dotProduct_smul,smul_eq_mul,
    dotProduct_comm w (singles n),orthogonal hw,zero_add] at g
  exact ⟨by unfold link; linarith only [h],g⟩

theorem separation_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ((n+3:ℕ):ℝ)*(root α n - (1-(1-2*α)^2)) * (root α n - rate α n) ≤
      (2*α)^2 * (1-root α n) := by
  obtain ⟨w,hw,he⟩ := normalized ha n
  obtain ⟨h1,h2⟩ := link_eq ha hw he
  have hx := (rate_order ha n).2.1
  have hb : 0 < link α w := by
    have := ha.1
    rw [h1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
      (sub_nonneg.mpr (constant_test ha n))) (by positivity)
  have hl : link α w * (link α w - (2*α)^2) ≤ (2*α)^2 * (1-root α n) * (w ⬝ᵥ w) := by
    have h := schwarz ha hw
    rw [show w ⬝ᵥ Hit.step α w = root α n * (w ⬝ᵥ w) - link α w by linarith only [h2]] at h
    linarith only [h]
  have hu : (w ⬝ᵥ w) * (root α n - rate α n) ≤ link α w := by
    linarith only [h2,inside_form ha hw]
  have ht := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hx)
  rw [mul_assoc,mul_assoc ((2*α)^2 * (1-root α n))] at ht
  have hy := mul_nonneg (sq_nonneg (2*α)) (sub_nonneg.mpr (root_le_one ha n))
  have hh := ht.trans (mul_le_mul_of_nonneg_left hu hy)
  rw [mul_comm _ (link α w)] at hh
  have hr := le_of_mul_le_mul_left hh hb
  rwa [h1,add_sub_cancel_right] at hr

end
end Theory.KitaevPauli.Ring.Trail
