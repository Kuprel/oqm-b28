import LowMirrorGap

/-!
# Two linear inequalities at the ends of the allowed interval
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

variable {c : ℝ}

def baseVector (t : ℝ) (i : ℕ) (u q : Cube n → ℝ) :=
  (raise n i)ᵀ *ᵥ u + D t n *ᵥ q

def firstVector (t c : ℝ) (i : ℕ) (u q : Cube n → ℝ) :=
  ((n:ℝ)-1) • baseVector t i u q + (c*localSlope u 0) • ((raise n i)ᵀ *ᵥ q)

def lastVector (t : ℝ) (i : ℕ) (u q : Cube n → ℝ) :=
  t • baseVector t i u q + (1-t^2) • ((raise n i)ᵀ *ᵥ q)

def certificate (t c : ℝ) (i : ℕ) (u q : Cube n → ℝ) : Prop :=
  (∀ j, 0 ≤ firstVector t c i u q j) ∧
  (∃ j, 0 < firstVector t c i u q j) ∧ ∀ j, 0 ≤ lastVector t i u q j

theorem pair_zero (ht : 0 < t) (hv : Positive (chargeAt t r n i) v 0)
    (ho : u ⬝ᵥ (raise n i *ᵥ v) = 0) (q : Cube n → ℝ) :
    baseVector t i u q ⬝ᵥ v + r * (((raise n i)ᵀ *ᵥ q) ⬝ᵥ v) = 0 := by
  have he := equation.mp (hv.eig.trans (zero_smul _ _))
  rw [baseVector,add_dotProduct,mulVec_transpose,← dotProduct_mulVec,ho,zero_add,
    ← symm_dot (site ht n).dsym,he,dotProduct_smul,smul_eq_mul,mulVec_transpose,← dotProduct_mulVec]
  ring

theorem reject (h : Selected t i u) (hc : Gap t c u)
    {q : Cube n → ℝ} (hq : certificate t c i u q) (hr : 0 < r)
    (hv : Positive (chargeAt t r n i) v 0) (ho : u ⬝ᵥ (raise n i *ᵥ v) = 0) : False := by
  have a : 0 < firstVector t c i u q ⬝ᵥ v := by
    obtain ⟨j,hj⟩ := hq.2.1
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hq.1 k) (hv.pos k).le)
      ⟨j,Finset.mem_univ _,mul_pos hj (hv.pos j)⟩
  have b : 0 ≤ lastVector t i u q ⬝ᵥ v :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hq.2.2 j) (hv.pos j).le
  have lo := lower h hc hr hv ho
  have up := range_bound (pos h) h.start (lt h) hv.pos (hv.eig.trans (zero_smul _ _))
  have p := pair_zero (pos h) hv ho q
  rw [firstVector,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at a
  rw [lastVector,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at b
  have y : 0 ≤ ((raise n i)ᵀ *ᵥ q) ⬝ᵥ v := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr up)
    linarith only [b,congrArg (fun x : ℝ => t * x) p]
  linarith only [a,congrArg (fun x : ℝ => ((n:ℝ)-1) * x) p,mul_le_mul_of_nonneg_right lo.le y]

theorem no_certificate (h : Selected t i u) (hc : Gap t c u) (q : Cube n → ℝ) :
    ¬ certificate t c i u q := by
  intro hq
  obtain ⟨_,hr,_,hv,ho⟩ := new_zero (pos h) (lt h) h.good (negative h)
  exact reject h hc hq hr hv ho

end
end Theory.KitaevCut.LowMirror
