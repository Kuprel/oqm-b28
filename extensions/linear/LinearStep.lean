import LinearBits

/-!
# Transporting one flip through the move matrix
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

theorem walk_halves (t : ℝ) (x : Vec (n+1)) :
    kept (walk (n+1) t *ᵥ x) =
      walk n t *ᵥ kept x + (4+4*t) • kept x + (2*t) • (T n *ᵥ added x) ∧
    added (walk (n+1) t *ᵥ x) =
      walk n t *ᵥ added x + (4:ℝ) • (J n *ᵥ added x) + (2*t) • (T n *ᵥ kept x) := by
  have he (m : ℕ) : walk m t = 1 + (plain m + t • paint m) := rfl
  simp only [he,add_mulVec,one_mulVec,smul_mulVec,sum_kept,sum_added,sc_top,sc_bot,
    (halves_plain _).1,(halves_plain _).2,(halves_paint _).1,(halves_paint _).2]
  constructor <;> module

theorem bit_step (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 ≤ x) (i : ℕ) :
    walk n t *ᵥ bit i x ≤ bit i (walk n t *ᵥ x) + (8:ℝ) • bit i x +
        (4:ℝ) • bit i (pair (i+1) x) := by
  induction n generalizing i with
  | zero =>
    change walk 0 t *ᵥ x ≤ walk 0 t *ᵥ x + (8:ℝ) • x + (4:ℝ) • x
    exact (le_add_of_nonneg_right (smul_nonneg (by norm_num) hx)).trans
      (le_add_of_nonneg_right (smul_nonneg (by norm_num) hx))
  | succ n ih =>
    cases i with
    | zero =>
      apply cmp_halves
      · simp only [bit0,sum_kept,sc_top,(walk_halves ..).1,(halves_T _).1,
          (halves_T _).2,(walk_halves ..).2,(pair_succ ..).2,pair0]
        intro a
        have he : 0 ≤ added x a := add_pos hx _
        have hj : 0 ≤ (J n *ᵥ added x) a := J_pos (add_pos hx) _
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        nlinarith only [he,hj,mul_le_mul_of_nonneg_right ht' he]
      · simp only [bit0,sum_added,sc_bot,(walk_halves ..).2,(halves_T _).1,
          (halves_T _).2,(walk_halves ..).1,(pair_succ ..).1,pair0]
        intro a
        have he : 0 ≤ kept x a := keep_pos hx _
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        nlinarith only [he,mul_nonneg ht.le he]
    | succ i =>
      apply cmp_halves
      · simp only [sum_kept,sc_top,(walk_halves ..).1,(bit_succ ..).1,(bit_succ ..).2,
          (pair_succ ..).1,bit_add,bit_smul,bit_T]
        intro a
        have he := ih (keep_pos hx) i a
        simp only [Pi.add_apply] at he ⊢
        linarith only [he]
      · simp only [sum_added,sc_bot,(walk_halves ..).2,(bit_succ ..).1,(bit_succ ..).2,
          (pair_succ ..).2,bit_add,bit_smul,bit_T,bit_J]
        intro a
        have he := ih (add_pos hx) i a
        simp only [Pi.add_apply] at he ⊢
        linarith only [he]

theorem growth_bit (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u 0)
    (hK : Bounded u K) (i : ℕ) :
    walk n t *ᵥ bit i u ≤ (scale n t + 12*K) • bit i u := by
  have h := bit_step ht ht' (show 0 ≤ u from hu.nonneg) i
  rw [mode ht hu,bit_smul] at h
  have e := bit_mono i (hK.2 (i+1))
  rw [bit_smul] at e
  intro a
  have hp : 0 ≤ bit i u a := bit_pos i hu.nonneg a
  have hf := h a
  have he := e a
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hf he ⊢
  nlinarith only [hf,he,mul_le_mul_of_nonneg_right hK.1 hp]

end
end Theory.KitaevCut.LinearPass
