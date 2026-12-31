import HarnackContact

/-!
# Constants for one induction step
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def shift (t : ℝ) := 8*(1+t)
def budget (t : ℝ) := 2*(power t+shift t)
def cost (t : ℝ) := budget t/4+shift t
def radius (t : ℝ) := 2+cost t/(2*t)
def ratio (t : ℝ) := radius t ^ 2

theorem power_pos (ht : 0 < t) : 0 < power t :=
  tilt_pos ht (tilt_pos ht (tilt_pos ht (by norm_num)))

theorem shift_pos (ht : 0 < t) : 0 < shift t := by unfold shift;positivity

theorem budget_le (ht : 0 < t) : cost t + power t ≤ budget t := by
  unfold cost budget
  linarith only [power_pos ht,shift_pos ht]

theorem cost_pos (ht : 0 < t) : 0 < cost t := by
  unfold cost budget
  have := power_pos ht
  have := shift_pos ht
  positivity

theorem radius_two (ht : 0 < t) : 2 ≤ radius t :=
  le_add_of_nonneg_right (div_nonneg (cost_pos ht).le (by positivity))

theorem radius_pos (ht : 0 < t) : 0 < radius t := by linarith only [radius_two ht]

theorem radius_room (ht : 0 < t) : radius t + radius t*ratio t ≤ radius t ^ 4 := by
  have h := radius_two ht
  unfold ratio
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (pow_nonneg (radius_pos ht).le 3),
    mul_le_mul_of_nonneg_right (show 1 ≤ radius t^2 by nlinarith) (radius_pos ht).le]

theorem Above.mono (h : Above B u s) (ha : Order A B) (hu : 0 ≤ u) :
    Above A u s := fun i => (ha.action hu i).trans (h i)

theorem Above.add_one (h : Above A u s) (hB : Above A v s) :
    Above A (u+v) s := by
  intro i
  rw [mulVec_add,Pi.add_apply,Pi.add_apply,mul_add]
  exact add_le_add (h i) (hB i)

theorem Above.shifted (h : Above A u s) (c : ℝ) : Above (A+c • 1) u (s+c) := by
  intro i
  rw [add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
  exact add_le_add (h i) le_rfl

theorem Above.raise (h : Above A u (cost t)) (hv : 0 ≤ u) (ht : 0 < t) (hf : F *ᵥ u = u) :
    Above (A+power t • F) u (budget t) := by
  intro i
  rw [add_mulVec,smul_mulVec,hf,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h i,mul_le_mul_of_nonneg_right (budget_le ht) (hv i)]

theorem shifted_ineq (ht : 0 < t) (hF : Entries F) (hs : F*F = 1) (hA : Minor A F (2*t))
    (hu : ∀ i, 0 < u i) (hg : A *ᵥ u = 0)
    (hv : u ≤ v) (hl : v ≤ radius t • u) (hp : Above A (F *ᵥ v) (cost t)) :
    F *ᵥ u ≤ ratio t • u := by
  have h := control (by positivity) (cost_pos ht).le hF hs hA hu hg hv hp
  have e : 1+cost t/(2*t) ≤ radius t := by unfold radius;linarith
  have m := h.trans (smul_le_smul_of_nonneg_right e
    (show 0 ≤ v from fun i => (hu i).le.trans (hv i)))
  have k := m.trans (smul_le_smul_of_nonneg_left hl (radius_pos ht).le)
  rwa [smul_smul,← sq,← ratio] at k

theorem shifted_size (ht : 0 < t) (hF : Entries F)
    (hu : ∀ i, 0 < u i) (hl : v ≤ radius t • u) (hp : F *ᵥ u ≤ ratio t • u) :
    v + F *ᵥ v ≤ (radius t ^ 4) • u := by
  have x := hF.action hl
  rw [mulVec_smul] at x
  have y := add_le_add hl (x.trans (smul_le_smul_of_nonneg_left hp (radius_pos ht).le))
  rw [smul_smul,← add_smul] at y
  exact y.trans (smul_le_smul_of_nonneg_right (radius_room ht) (fun i => (hu i).le))

end
end Theory.KitaevCut.Harnack
