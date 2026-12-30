import InsetRayResponse

/-!
# Solving the transfer equations column by column

All columns have the same operator. The residual estimates use the
bounded inverse obtained from the actual responses, without computing
any inverse inside the kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Machine.Minor
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J]
    {A : Bool → Matrix I I ℝ} {B : Bool → Matrix J J ℝ} {L : Joint I J}
    {X Z : N → Matrix I J ℝ} {d : ℝ}

theorem effect_bundle (L : Joint I J) (X : N → Matrix I J ℝ) :
    L * bundle X = bundle (fun t => effect L (X t)) := by
  ext ⟨i,j⟩ t
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,bundle,effect,of_apply]

theorem matched_bundle (A : Bool → Matrix I I ℝ) (B : Bool → Matrix J J ℝ)
    (X : N → Matrix I J ℝ) :
    matched A B * bundle X =
      bundle (fun t => A false * X t * (B false)ᵀ) +
      bundle (fun t => A true * X t * (B true)ᵀ) := by
  rw [matched,Matrix.add_mul,effect_bundle,effect_bundle]
  simp only [effect_tensor]

omit [Fintype I] [Fintype J] in
theorem bundle_subtract (X Z : N → Matrix I J ℝ) :
    bundle (fun t => X t - Z t) = bundle X - bundle Z := by ext; rfl

def projected (A : Bool → Matrix I I ℝ) (B : Bool → Matrix J J ℝ)
    (X : N → Matrix I J ℝ) :=
  bundle X - (bundle (fun t => A false * X t * (B false)ᵀ) +
    bundle (fun t => A true * X t * (B true)ᵀ))

variable [DecidableEq I] [DecidableEq J] {a : Basis I} {b : Basis J}

theorem recover_projected (h : Resolves (matched A B) L) (X : N → Matrix I J ℝ) :
    L * projected A B X = bundle X := by
  rw [projected,← matched_bundle]
  have hz : (1-matched A B) * bundle X = bundle X - matched A B * bundle X := by
    rw [Matrix.sub_mul,Matrix.one_mul]
  rw [← hz,← Matrix.mul_assoc,show L*(1-matched A B) = 1 from h,Matrix.one_mul]

theorem project_error (h : Resolves (matched A B) L) (hl : Box L (2^14))
    (hs : Fintype.card I * Fintype.card J ≤ 16384)
    (hr : Box (bundle X - projected A B Z) d) (hd : 0 ≤ d) :
    Box (bundle (fun t => effect L (X t)) - bundle Z) (2^28*d) := by
  have hh := hl.product hr
  rw [Matrix.mul_sub,recover_projected h,effect_bundle,Fintype.card_prod] at hh
  refine hh.weaken ?_
  have ht : ((Fintype.card I * Fintype.card J:ℕ):ℝ) ≤ 16384 := by exact_mod_cast hs
  exact le_trans (mul_le_mul_of_nonneg_right ht (show 0 ≤ (2:ℝ)^14*d by positivity)) (by ring_nf; exact le_rfl)

theorem gram_eq (ha : a.Stable) (hb : b.Stable) :
    gram a b = effect (sameInverse a b) (a.initial*b.initialᵀ) := by
  have he := (same_resolves ha hb).solution (common_step ha hb)
  ext i j
  have ht := congrFun he (i,j)
  simpa [gram,effect,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    startPair,Basis.seed,Matrix.mul_apply] using ht

theorem mixed_control (ha : Strong a) (hb : Strong b)
    (hs : Fintype.card I * Fintype.card J ≤ 16384)
    (hr : Box (bundle X - projected (fun d => (a.trans d)ᵀ) b.trans Z) d) (hd : 0 ≤ d) :
    Box (bundle (fun t => effect (mixedInverse a b) (X t)) - bundle Z) (2^28*d) :=
  project_error (mixed_resolves ha.stable hb.stable) (ha.mixed hb) hs hr hd

theorem drop_identity (L : Joint I J) (X : N → Matrix I J ℝ) :
    bundle (fun t => effect (L - 1) (X t)) =
      bundle (fun t => effect L (X t)) - bundle X := by
  rw [← effect_bundle,← effect_bundle,Matrix.sub_mul,Matrix.one_mul]

end
end Theory.KitaevCut.Inset.Ends.Line
