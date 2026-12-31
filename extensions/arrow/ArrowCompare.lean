import ArrowLimit

/-!
# Comparing the singleton and empty endpoints after one forward insertion
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

def gain (x y : Vec n) :=
  singleSum y * x (vac n) - singleSum x * y (vac n)

def changeAt (t : ℝ) (k : ℕ) (x : Vec n) :=
  gain (walk n t ^ k *ᵥ x) (walk n t ^ k *ᵥ (forward n *ᵥ x))

theorem gain_scale (c : ℝ) (x y : Vec n) :
    gain (c • x) y = c * gain x y := by
  rw [gain,single_scale,Pi.smul_apply,smul_eq_mul,gain]
  ring

theorem change_scale (t c : ℝ) (k : ℕ) (x : Vec n) :
    changeAt t k (c • x) = c^2 * changeAt t k x := by
  simp only [changeAt,gain,mulVec_smul,single_scale,Pi.smul_apply,smul_eq_mul]
  ring

theorem gain_continuous (t : ℝ) (k n : ℕ) : Continuous (changeAt (n:=n) t k) := by
  have hx : Continuous (fun x : Vec n => walk n t ^ k *ᵥ x) :=
    continuous_const.matrix_mulVec continuous_id
  have hy : Continuous (fun x : Vec n => walk n t ^ k *ᵥ (forward n *ᵥ x)) :=
    hx.comp (continuous_const.matrix_mulVec continuous_id)
  exact ((single_limit.comp hy).mul ((continuous_apply _).comp hx)).sub
    ((single_limit.comp hx).mul ((continuous_apply _).comp hy))

theorem gain_identity (hu : Good (D t n) u 0) (x : Vec n) :
    t * gain u x = (D t n *ᵥ x) (vac n) * u (vac n) := by
  have he := vac_apply t u
  rw [hu.eig,zero_smul,Pi.zero_apply] at he
  rw [gain,vac_apply]
  linear_combination x (vac n) * he

theorem gain_neg (ht : 0 < t) (hu : Good (D t n) u 0)
    (hk : (D t n *ᵥ (walk n t ^ k *ᵥ (forward n *ᵥ u))) (vac n) < 0) :
    changeAt t k u < 0 := by
  rw [changeAt,powers ht hu,gain_scale]
  refine mul_neg_of_pos_of_neg (pow_pos (scale_pos ht n) _) ?_
  rw [← mul_lt_mul_iff_right₀ ht,gain_identity hu,mul_zero]
  exact mul_neg_of_neg_of_pos hk (hu.pos (site ht n).neg (site ht n).conn _)

theorem long_loss (ht : 0 < t) (hu : Good (D t n) u 0) (hl : changeAt t k u < 0) :
    ∀ᶠ j in atTop, changeAt t k (vector t n (2*j)) < 0 := by
  have hp := free_pos ht hu
  have h := ((gain_continuous t k n).tendsto _).comp (free_limit ht hu)
  have hh : changeAt t k ((u ⬝ᵥ free n) • u) < 0 := by
    rw [change_scale]
    exact mul_neg_of_pos_of_neg (by positivity) hl
  filter_upwards [h.eventually (gt_mem_nhds hh)] with j hj
  simp only [Function.comp_apply,change_scale] at hj
  exact neg_of_mul_neg_right hj (sq_nonneg _)

def Pass (n k m : ℕ) (t : ℝ) := 0 ≤ changeAt t k (vector t n m)

theorem losses (ht : 0 < t) (hu : Good (D t n) u 0)
    (hσ : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) (hm : 0 < flow t m u) :
    ∃ k ≥ m, ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  obtain ⟨k,hk,hd⟩ := decrease ht hu hσ hm
  exact ⟨k,hk,(long_loss ht hu (gain_neg ht hu hd)).mono (fun _ h => h.not_ge)⟩

end
end Theory.KitaevCut.Arrow
