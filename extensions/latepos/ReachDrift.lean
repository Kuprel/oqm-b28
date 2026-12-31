import ReachEnvelope

/-!
# Bounding the change of the involution after one step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x : Vec n}

theorem edge_abs (hx : 0 ≤ x) : ∀ i, |(edge n *ᵥ x) i| ≤ ((4:ℝ) • x) i := by
  induction n with
  | zero =>
    intro i
    rw [edge,drift,paint_zero,mul_zero,zero_mul,sub_self,T,sub_mulVec,smul_mulVec,
      one_mulVec,zero_mulVec,zero_sub,Pi.neg_apply,abs_neg,Pi.smul_apply,smul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hx i))]
  | succ n ih =>
    rw [edge_succ]
    have h := block_pair (edge n) 0 0 (-edge n) x
    simp only [zero_mulVec,add_zero,zero_add,neg_mulVec] at h
    apply sides_bound
    · erw [h.1,sc_top]
      exact ih (keep_pos hx)
    · erw [h.2,sc_bot]
      intro i
      rw [Pi.neg_apply,abs_neg]
      exact ih (add_pos hx) i

theorem paint_abs (hx : 0 ≤ x) (i : Cube n) :
    |(drift (paint n) *ᵥ x) i| ≤ 4*(x i + (T n *ᵥ x) i) := by
  have he := edge_abs hx i
  rw [edge,sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,abs_le] at he
  have hp : 0 ≤ (T n *ᵥ x) i := T_pos hx i
  rw [abs_le]
  constructor <;> linarith only [hp,he.1,he.2]

theorem plain_abs (hx : 0 ≤ x) :
    ∀ i, |(drift (plain n) *ᵥ x) i| ≤ ((8:ℝ) • localSum x) i := by
  induction n with
  | zero =>
    simp [drift,plain_zero,localSum]
  | succ n ih =>
    rw [drift_plain]
    have h := block_pair (drift (plain n)) 0 ((8:ℝ) • (1-J n))
      (-drift (plain n) - (4:ℝ) • drift (J n)) x
    simp only [smul_mulVec,sub_mulVec,one_mulVec,neg_mulVec,zero_mulVec,add_zero] at h
    apply sides_bound
    · erw [h.1,sc_top,(local_step x).1]
      exact ih (keep_pos hx)
    · erw [h.2,sc_bot,(local_step x).2,four_first]
      intro i
      have h1 := ih (add_pos hx) i
      have h2 := pair_envelope (add_pos hx) i
      have hx1 : 0 ≤ kept x i := keep_pos hx i
      have hx2 : 0 ≤ (J n *ᵥ kept x) i := J_pos (keep_pos hx) i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,abs_le] at h1 h2 ⊢
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hx1,hx2]

theorem walk_drift (t : ℝ) (n : ℕ) :
    drift (walk n t) = drift (plain n) + t • drift (paint n) := by
  change drift (1+(plain n + t • paint n)) = _
  simp only [drift,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem drift_abs (ht : 0 < t) (hx : 0 ≤ x) (i : Cube n) :
    |(drift (walk n t) *ᵥ x) i| ≤
      ((8:ℝ) • localSum x + (4*t) • (x + bit 0 x)) i := by
  rw [walk_drift,add_mulVec,smul_mulVec,bit0,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,Pi.add_apply]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos ht]
  have hp := plain_abs hx i
  simp only [Pi.smul_apply,smul_eq_mul] at hp
  linarith only [hp,mul_le_mul_of_nonneg_left (paint_abs hx i) ht.le]

end
end Theory.KitaevCut.Reach
