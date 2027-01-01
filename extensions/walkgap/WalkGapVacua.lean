import WalkGapSpan

/-!
# The empty state and the signed constant state span the half-coupling ground space
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open scoped MatrixOrder Matrix.Norms.L2Operator
open KitaevStrict

def empty (n : ℕ) : Bits (n+3) → ℂ := Pi.single (vac n) 1

def flat (n : ℕ) := dress (fun _ : Config n => 1)

theorem as_pair (v w : Config n → ℝ) :
    star (dress v) ⬝ᵥ dress w = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  rw [dotProduct,dotProduct,← Fintype.sum_subtype_add_sum_subtype negative,Complex.ofReal_sum]
  have h : (∑ x : {x : Bits (n+3) // ¬negative x},
      star (dress v) x.1 * dress w x.1) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [dress,x.2]
  rw [h,add_zero]
  apply Finset.sum_congr rfl
  intro x _
  rw [Pi.star_apply,dress_config,star_mul,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_ofReal,mul_assoc,dress_sign,Complex.ofReal_mul]

theorem empty_pair (n : ℕ) : star (empty n) ⬝ᵥ empty n = 1 := by
  simp [empty,dotProduct,Pi.single_apply]

theorem flat_pair (n : ℕ) : star (flat n) ⬝ᵥ flat n = ((2^(n+2):ℝ):ℂ) := by
  rw [flat,as_pair]
  simp [dotProduct,states]

theorem empty_dress (v : Config n → ℝ) : star (empty n) ⬝ᵥ dress v = 0 := by
  have h : ¬negative (vac n) := by rw [negative,vac_eq,parity_vacuum]; norm_num
  rw [dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : i = vac n
  · subst i; simp [dress,h]
  simp [empty,e]

theorem flat_empty (n : ℕ) : star (flat n) ⬝ᵥ empty n = 0 := by
  have h : ¬negative (vac n) := by rw [negative,vac_eq,parity_vacuum]; norm_num
  simp [empty,flat,dotProduct,Pi.single_apply,dress,h]

theorem at_half (n : ℕ) : JW.H (n+3) 0 = hamiltonian (n+3) (1/2) := by
  rw [JW.ham_rescale (by omega) 0 _ (by norm_num)]
  norm_num

theorem kill_empty (n : ℕ) : charge (n+3) (1/2) *ᵥ empty n = 0 := by
  rw [empty,vacuum_charge]
  norm_num

theorem kill_flat (n : ℕ) : charge (n+3) (1/2) *ᵥ flat n = 0 := by
  have h : Commute (charge (n+3) (1/2)) (dual (n+3)) := commutes (by omega) _
  rw [flat,← vacuum_dual,mulVec_mulVec,h.eq,← mulVec_mulVec,vacuum_charge]
  norm_num

theorem half_projection (hn : 512 < n+3) :
    JW.P (n+3) = outer (empty n) + (((2^(n+2):ℝ):ℂ)⁻¹) • outer (flat n) := by
  have h := JW.proj (show 1 < n+3 by omega)
  refine projection_trace (ι := Bits (n+3)) (A := JW.P (n+3)) (u := empty n)
    (v := flat n) (M := (2:ℝ)^(n+2)) h ?_ (project_fixed (u := empty n) h (JW.reference hn) ?_)
    (project_fixed (u := flat n) h (JW.reference hn) ?_) (empty_pair n)
    (empty_dress (fun _ : Config n => 1)) (flat_empty n) (flat_pair n) (by positivity)
  · rw [JW.P,trace_add,JW.tr_q,JW.tr_p]
    norm_num
  · rw [at_half,hamiltonian,pow_two,smul_mulVec,← mulVec_mulVec,kill_empty,
      mulVec_zero,smul_zero]
  · rw [at_half,hamiltonian,pow_two,smul_mulVec,← mulVec_mulVec,kill_flat,
      mulVec_zero,smul_zero]

end
end Theory.KitaevPauli.Ring.WalkGap
