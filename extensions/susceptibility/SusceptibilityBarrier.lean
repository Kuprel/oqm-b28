import SusceptibilitySignal

/-!
# Comparison at the first pair

Removing the first adjacent flip leaves nonpositive off-diagonal entries.
On nonnegative test vectors the resulting quadratic form has a stronger
lower bound. The resulting contraction factor is strictly less than one.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem pair_pos (ht : 0 < t) {v : Cube (n+1) → ℝ} (h : 0 ≤ v) :
    0 ≤ J (n+1) *ᵥ v :=
  fun x => Finset.sum_nonneg fun y _ => mul_nonneg ((endpoint ht n).jpos x y) (h y)

theorem pair_mono (ht : 0 < t) {v f : Cube (n+1) → ℝ} (h : f ≤ v) :
    J (n+1) *ᵥ f ≤ J (n+1) *ᵥ v := by
  have := pair_pos ht (sub_nonneg.mpr h)
  rwa [mulVec_sub,sub_nonneg] at this

theorem potential_ge (ht : 0 < t) (n : ℕ) :
    u t n ≤ (4*(1+t)) • potential t n := by
  apply maximum (mass_low ht n) (by positivity) (mass_neg ht n)
  rw [mass_ground ht,mulVec_smul,potential_eq ht]
  exact sub_le_self _ (smul_nonneg (by norm_num) (pair_pos ht (u_pos ht n)))

theorem loss_ge (ht : 0 < t) (n : ℕ) :
    deficit t t n ≤ (1+t)*loss t n := by
  have h := dotProduct_le_dotProduct_of_nonneg_left (potential_ge ht n) (source_pos ht n)
  rw [dotProduct_smul,smul_eq_mul] at h
  rw [← source_pair ht,loss_potential ht]
  linarith only [mul_le_mul_of_nonneg_left h (value_pos ht n).le]

theorem barrier_low (ht : 0 < t) {v : Cube (n+1) → ℝ} (h : 0 ≤ v) :
    (4*(1+t)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (barrier t n *ᵥ v) := by
  have a := (ground ht n).least v
  rw [q_eq (endpoint ht n).dsym] at a
  rw [barrier,mass,shifted]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_sub,
    dotProduct_smul,smul_eq_mul]
  linarith only [a,mul_nonneg ht.le (dotProduct_nonneg_of_nonneg h (pair_pos ht h))]

theorem barrier_ground (ht : 0 < t) (n : ℕ) :
    barrier t n *ᵥ u t n =
      (4*(1+t)) • u t n + (2*t) • (J (n+1) *ᵥ u t n) := by
  rw [barrier,add_mulVec,mass_ground ht,smul_mulVec]
  module

theorem barrier_potential (ht : 0 < t) (n : ℕ) :
    barrier t n *ᵥ potential t n =
      u t n + (2*t+4) • (J (n+1) *ᵥ potential t n) := by
  rw [barrier,add_mulVec,potential_eq ht,smul_mulVec]

noncomputable def level (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 1/(4*(1+t)) + ((2*t+4)/(2*t))*level t k

theorem level_pos (ht : 0 < t) (k : ℕ) : 0 ≤ level t k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [level]; positivity

theorem level_bounds (ht : 0 < t) (k : ℕ) :
    1 ≤ level t (k+1) * (4*(1+t)) ∧
    (2*t+4) * level t k ≤ level t (k+1) * (2*t) := by
  have ha := level_pos ht k
  rw [level]
  constructor
  · calc
      _ = 1/(4*(1+t))*(4*(1+t)) := by field_simp
      _ ≤ _ := by gcongr;exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul _ _ (2*t),mul_right_comm _ (level t k),div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

def excess (t : ℝ) (n k : ℕ) :=
  clip (potential t n) (level t k • u t n)

theorem barrier_step (ht : 0 < t) (n k : ℕ) :
    barrier t n *ᵥ (potential t n - level t (k+1) • u t n) ≤
      (2*t+4) • (J (n+1) *ᵥ excess t n k) := by
  refine le_trans ?_ (smul_le_smul_of_nonneg_left (pair_mono ht (clip_ge _ _)) (by positivity))
  rw [mulVec_sub,mulVec_smul,barrier_potential ht,barrier_ground ht,mulVec_sub,mulVec_smul]
  intro i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨ha,hb⟩ := level_bounds ht k
  linarith only [mul_le_mul_of_nonneg_right ha (u_pos ht n i),
    mul_le_mul_of_nonneg_right hb (pair_pos ht (u_pos ht n) i)]

def factor (t : ℝ) := (2*t+4)/(4*(1+t))

theorem factor_range (ht : 0 < t) : factor t ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold factor;positivity,(div_lt_one (by positivity : 0 < 4*(1+t))).mpr (by linarith)⟩


end
end Theory.KitaevCut.Susceptibility
