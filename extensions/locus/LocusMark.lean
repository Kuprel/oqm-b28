import LocusMargin
import LocusTilt

/-!
# Mark the indices at which the integer witness is strictly negative
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


def Marked (n i : ℕ) : Prop := (witness n).coeff i < 0

def row (n : ℕ) : Set ℝ := {x | ∃ i, Marked n i ∧ x = node (size n) i}

theorem mark_iff (hi : i ≤ size n) :
    Marked n i ↔ 1/(4:ℝ)^n < profile n (n*n) i := by
  rw [Marked,← not_le,profile_order n i hi,not_le]

theorem mark_bound (h : Marked n i) : i ≤ 2*(n*n) := by
  have hb : i ≤ size n := by
    by_contra! hc
    have h₀ := Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_witness n).trans_lt hc)
    exact h.ne h₀
  by_contra! hi
  have ha := (mark_iff hb).mp h
  rw [profile_end _ _ _ hi] at ha
  exact ha.not_ge (by positivity)

theorem mark_lt (hn : 0 < n) (h : Marked n i) : i < size n := by
  have hp := mark_bound h
  have hq : 0 < n*n := by positivity
  unfold size
  omega

theorem origin (hn : 0 < n) : Marked n 0 := by
  rw [mark_iff (Nat.zero_le _),(profile_start n (show 0 < n*n by positivity)).1]
  exact (div_lt_one (by positivity : (0:ℝ) < 4^n)).mpr
    (one_lt_pow₀ (by norm_num) hn.ne')

theorem zero_row (hn : 0 < n) : (0:ℝ) ∈ row n :=
  ⟨0,origin hn,by simp [node]⟩

theorem row_mem (hn : 0 < n) (h : x ∈ row n) : x ∈ Ico (0:ℝ) 1 := by
  obtain ⟨i,hi,rfl⟩ := h
  have h₁ := size_pos hn
  exact ⟨by unfold node; positivity,(div_lt_one (by positivity : (0:ℝ) < size n)).mpr
    (by exact_mod_cast mark_lt hn hi)⟩

theorem uniform_bound (hn : 0 < n) (h : x ∈ row n) :
    1/(20:ℝ)^n ≤ average n x := by
  obtain ⟨i,hi,rfl⟩ := h
  have h₀ := mark_lt hn hi
  have h₁ := node_mem h₀.le
  have h₂ : 1/(5:ℝ)^n ≤ weight (size n) i (node (size n) i) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (mode_lower h₀).trans
      (mul_le_mul_of_nonneg_right (range_card n) (weight_nonneg h₁ _ _))
  apply le_trans _ (term_le_average h₁ h₀.le)
  rw [show (20:ℝ)=4*5 by norm_num,mul_pow,← one_mul (1:ℝ),← div_mul_div_comm]
  exact mul_le_mul ((mark_iff h₀.le).mp hi).le h₂ (by positivity) (profile_bounds _ _ _).1

end
end Theory.KitaevCut.Locus
