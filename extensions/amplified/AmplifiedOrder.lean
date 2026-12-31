import AmplifiedPair

/-!
# Transferring the estimate between the two inverses

The same comparison matrix works for the original potential and
for the second one. Their multiplying factors differ by a fixed ratio.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem barrier_maximum (ht : 0 < t) {v f : Cube (n+1) → ℝ}
    (h : barrier t n *ᵥ v ≤ barrier t n *ᵥ f) : v ≤ f := by
  have hlow := barrier_low ht (show 0 ≤ clip v f from clip_pos _ _)
  have a := hlow.trans (clip_estimate (barrier_neg ht n) v f)
  rw [mulVec_sub] at a
  have c := dotProduct_le_dotProduct_of_nonneg_left (sub_nonpos.mpr h) (clip_pos v f)
  rw [dotProduct_zero] at c
  have e : clip v f = 0 := dot_self_eq_zero' (le_antisymm
    (nonpos_of_mul_nonpos_right (a.trans c) (by positivity : 0 < 4*(1+t)))
    (dot_self_nonneg _))
  exact sub_nonpos.mp ((clip_ge v f).trans e.le)

def rate (t a : ℝ) := (2*t+4)/(2*t+4+a)

theorem rate_pos (ht : 0 < t) (ha : 0 ≤ a) : 0 < rate t a := by
  unfold rate
  positivity

theorem rate_lt_one (ht : 0 < t) (ha : 0 < a) : rate t a < 1 :=
  (div_lt_one (by positivity : 0 < 2*t+4+a)).mpr (lt_add_of_pos_right _ ha)

theorem barrier_weight (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) :
    barrier t n *ᵥ weight t a n =
      u t n + (2*t+4+a) • (J (n+1) *ᵥ weight t a n) := by
  have h := weight_eq ht ha hb n
  rw [stronger,sub_mulVec,smul_mulVec] at h
  rw [barrier,add_mulVec,smul_mulVec,← h]
  module

theorem potential_order (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) : potential t n ≤ weight t a n := by
  apply maximum (stronger_low ht ha n) hb (stronger_neg ht ha n)
  rw [weight_eq ht ha hb,stronger,sub_mulVec,smul_mulVec,potential_eq ht]
  exact sub_le_self _ (smul_nonneg (by positivity) (pair_pos ht (potential_pos ht n)))

theorem ratio_step (ht : 0 < t) (ha : 0 ≤ a) (k : ℕ) :
    rate t a ^ (k+1) * (2*t+4+a) = (2*t+4) * rate t a ^ k := by
  rw [pow_succ,rate,mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]

theorem potential_majorant (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n k : ℕ) :
    potential t n ≤ level t k • u t n + rate t a ^ k • weight t a n := by
  induction k with
  | zero => rw [level,zero_smul,pow_zero,one_smul,zero_add];exact potential_order ht ha hb n
  | succ k ih =>
    apply barrier_maximum ht
    rw [barrier_potential ht,mulVec_add,mulVec_smul,mulVec_smul,
      barrier_ground ht,barrier_weight ht ha hb]
    have he := pair_mono ht ih
    rw [mulVec_add,mulVec_smul,mulVec_smul] at he
    intro i
    have q := he i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at q ⊢
    obtain ⟨hc,hd⟩ := level_bounds ht k
    have hf := rate_pos ht ha
    linarith only [mul_le_mul_of_nonneg_right hc (u_pos ht n i),
      mul_le_mul_of_nonneg_right hd (pair_pos ht (u_pos ht n) i),
      mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*t+4),
      mul_nonneg (pow_nonneg hf.le (k+1)) (u_pos ht n i),
      congrArg (fun x => x * (J (n+1) *ᵥ weight t a n) i) (ratio_step ht ha k)]

theorem loss_control (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n k : ℕ) :
    loss t n ≤ 4*level t k * deficit t t n + cap t a * rate t a ^ k := by
  have a := dotProduct_le_dotProduct_of_nonneg_left (potential_majorant ht ha hb n k) (source_pos ht n)
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at a
  rw [loss_potential ht,← source_pair ht]
  linarith only [mul_le_mul_of_nonneg_left a (value_pos ht n).le,
    mul_le_mul_of_nonneg_right (rescaled_bound ht ha hb n)
      (pow_nonneg (rate_pos ht ha).le k)]

end
end Theory.KitaevCut.Amplified
