import LowMirrorAngle

/-!
# A lower bound on the strength of a second directed zero
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

variable {c : ℝ}

def Gap (t c : ℝ) (u : Cube n → ℝ) : Prop :=
  0 ≤ c ∧ ∀ v, u ⬝ᵥ v = 0 → c^2 * (v ⬝ᵥ v) ≤ (D t n *ᵥ v) ⬝ᵥ (D t n *ᵥ v)

theorem zero_gap (t : ℝ) (u : Cube n → ℝ) : Gap t 0 u := by
  exact ⟨le_rfl,fun _ _ => by rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]; exact dot_self_nonneg _⟩

theorem projection (hu : Good (D t n) u 0) (hc : Gap t c u) (v : Cube n → ℝ) :
    c^2 * ((v ⬝ᵥ v) - (u ⬝ᵥ v)^2) ≤ (D t n *ᵥ v) ⬝ᵥ (D t n *ᵥ v) := by
  let x := v - (u ⬝ᵥ v) • u
  have hp : u ⬝ᵥ x = 0 := by
    unfold x
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,hu.unit,mul_one,sub_self]
  have h := hc.2 x hp
  unfold x at h
  simp only [mulVec_sub,mulVec_smul,hu.eig,zero_smul,smul_zero,sub_zero,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hu.unit,dotProduct_comm v u] at h
  linarith only [h]

theorem lower (h : Selected t i u) (hc : Gap t c u) (hr : 0 < r)
    (hv : Positive (chargeAt t r n i) v 0) (ho : u ⬝ᵥ (raise n i *ᵥ v) = 0) :
    c * localSlope u 0 < ((n:ℝ)-1) * r := by
  have he : D t n *ᵥ v = (-r) • (raise n i *ᵥ v) :=
    equation.mp (hv.eig.trans (zero_smul _ _))
  have hp : 0 < v ⬝ᵥ v := Finset.sum_pos (fun _ _ => mul_pos (hv.pos _) (hv.pos _)) Finset.univ_nonempty
  have hi := lt h
  have a := angle h.good.unit hi hp ho
  have b := projection h.good hc v
  rw [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at b
  have l : (c * (u ⬝ᵥ (raise n i *ᵥ u)))^2 < r^2 := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg c),b,
      mul_lt_mul_of_pos_left (shorter hi hv.pos) (sq_pos_of_pos hr)]
  have d := (abs_lt.mp ((sq_lt_sq.mp l).trans_eq (abs_of_pos hr))).1
  have hn : (1:ℝ) < n := by
    have := h.start
    exact_mod_cast (show 1 < n by omega)
  linarith only [mul_le_mul_of_nonneg_left h.loss hc.1,
    mul_lt_mul_of_pos_left d (sub_pos.mpr hn)]

end
end Theory.KitaevCut.LowMirror
