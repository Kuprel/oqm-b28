import ReturnSigns

/-!
# Polynomial signs near zero and on compact positive regions
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment

theorem vacuum_fixed (n : ℕ) : kernel 0 n *ᵥ blank n = mass 0 n • blank n := by
  rw [kernel,step,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,
    one_mulVec,← mulVec_mulVec,start,zero_smul,mulVec_zero,sub_zero,← add_smul]
  congr 1
  rw [mass,height]
  ring

theorem zero_value (n m : ℕ) : count 0 n m = mass 0 n ^ (2*m) := by
  have h : kernel 0 n ^ m *ᵥ blank n = mass 0 n ^ m • blank n := by
    induction m with
    | zero => simp only [pow_zero,one_mulVec,one_smul]
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,vacuum_fixed,smul_smul,pow_succ]
  have hu : blank n ⬝ᵥ blank n = 1 := by simp [blank]
  simp only [count,h,smul_dotProduct,dotProduct_smul,hu,smul_eq_mul,mul_one,
    ← pow_add,← two_mul]

theorem negative_zero (hn : 0 < n) : evaluate 0 (witness n) < 0 := by
  rw [eval_witness,zero_value,sub_neg]
  exact lt_mul_of_one_lt_left (by unfold mass; positivity) (one_lt_pow₀ (by norm_num) hn.ne')

def failure (n : ℕ) : Set ℝ := Icc 0 1 ∩ {z | 0 ≤ evaluate z (witness n)}

theorem compact_failure (n : ℕ) : IsCompact (failure n) := by
  have h : Continuous (fun t => evaluate t (witness n)) :=
    (witness n).continuous_eval₂ (Int.castRingHom ℝ)
  exact isCompact_Icc.inter_right (isClosed_le continuous_const h)

theorem uniform_sign (ht : 0 < t) (hn : 0 < n)
    (h : 25 < 2*bulk t*((n:ℝ)+1)) : 0 < evaluate t (witness n) := by
  obtain ⟨u,s,hs⟩ := exists_arm ht n
  have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have hr : 1-1/(2+t) = 1/(2+t)*(1+t) := by field_simp; ring
  have hh := (abs_le.mp (finite_error ht ha hr hs)).2
  change √(2*bulk t)*√((n:ℝ)+1) - 1/(2+t)*s ≤ 2 at hh
  have hb : 0 ≤ 2*bulk t := mul_nonneg (by norm_num) (density_nonneg ha)
  have hc : 5 < √(2*bulk t)*√((n:ℝ)+1) := by
    rw [← Real.sqrt_mul hb]
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith only [h])
  by_contra! h₀
  have hg := bound_of_passed ht hn ((witness_nonpos _ _).mp h₀)
  rw [← signed_signal ht hs] at hg
  have hsmall : s ≤ 3*(2+t) := by nlinarith
  have hv : 1/(2+t)*s ≤ 3 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hsmall
  linarith only [hc,hh,hv]

theorem uniform_tail (ha : lastLimit < a) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ Ici a, 0 < evaluate z (witness m) := by
  have he := rootLimit_mem.1.trans rootLimit_le_lastLimit
  have ha₀ := he.trans_lt ha
  have hu : 1/(2+a) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+a)).mpr (by linarith)⟩
  have hc : ContinuousOn densityE (Icc 0 (1/(2+a))) :=
    density_continuous.mono fun _ hz => ⟨hz.1,hz.2.trans hu.2⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu.1) hc
  have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨hx.1,hx.2.trans hu.2⟩
  have hb : 0 < densityE x := by
    apply lt_of_le_of_ne (density_nonneg hx')
    intro h
    have hlo := first_zero_from_roots.2 (show x ∈ {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧
      densityE α = 0} from ⟨hx',h.symm⟩)
    have hv : 1/(2+a) < 1/(2+lastLimit) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact hv.not_ge (hlo.trans hx.2)
  obtain ⟨N,hN⟩ := exists_nat_gt (25/(2*densityE x))
  refine ⟨N+1,fun m hm z hz => uniform_sign (ha₀.trans_le hz) (by omega) ?_⟩
  have hh : 25/(2*densityE x) < (m:ℝ)+1 := hN.trans_le (by
    have hle : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    linarith)
  change a ≤ z at hz
  have hz₀ := ha₀.trans_le hz
  have hxz : densityE x ≤ bulk z :=
    hmin (show 1/(2+z) ∈ Icc (0:ℝ) (1/(2+a)) from
      ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by linarith)⟩)
  linarith only [(div_lt_iff₀ (by positivity : 0 < 2*densityE x)).mp hh,
    mul_le_mul_of_nonneg_right hxz (show 0 ≤ (m:ℝ)+1 by positivity)]

end
end Theory.KitaevCut.Return
