import InverseConeWindow

/-!
# Uniform error and a strict sign obstruction
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {u v : Vec n}

theorem Window.mem (h : Window p α a b d K) : α ∈ Ioo (0:ℝ) (1/2) :=
  ⟨h.pos,h.first.trans (h.width.trans h.last)⟩

theorem Window.inside (h : Window p α a b d K) (hβ : β ∈ Icc a b) :
    β ∈ Ioo (0:ℝ) (1/2) :=
  ⟨(h.pos.trans h.first).trans_le hβ.1,hβ.2.trans_lt h.last⟩

theorem Window.bound (h : Window p α a b d K) (hβ : β ∈ Icc a b)
    (hn : 18 ≤ (n+3:ℝ)*d)
    (hu : nsq (charge (n+3) α *ᵥ u) = 2 * ringE α n * nsq u) :
    (n+3:ℝ)*d * nsq (defect α β u) ≤ 5 * nsq u := by
  have hb := h.inside hβ
  have h₁ := (abs_le.mp (ring_error (Ioo_subset_Icc_self h.mem) n)).2
  have h₂ := (abs_le.mp (ring_error (Ioo_subset_Icc_self hb) n)).1
  rw [h.zero,mul_zero,sub_zero] at h₁
  push_cast at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h.low β hβ) (by positivity : 0 ≤ (n:ℝ)+3)
  have h₄ : (n+3:ℝ)*d ≤ 2*ringE β n := by linarith only [h₂,h₃,hn]
  have h₅ : β^2 * ringE α n ≤ 5/2 := by
    have r := mul_le_mul_of_nonneg_left h₁ (sq_nonneg β)
    nlinarith only [r,hb.1,hb.2]
  linarith only [mul_le_mul_of_nonneg_right h₄ (size_nonneg (defect α β u)),
    defect_bound hb hu,mul_le_mul_of_nonneg_right h₅ (size_nonneg u)]

theorem Window.strict (h : Window p α a b d K) (hK : 0 ≤ K)
    (hβ : β ∈ Icc a b) (hsize : 0 < nsq u) (hn : 20 < (n+3:ℝ)*d*α^2)
    (he : (n+3:ℝ)*d * nsq (defect α β u) ≤ 5 * nsq u) :
    form β u < -K * nsq u := by
  by_contra! hf
  have hab := h.first.trans_le hβ.1
  have hu : α/2 * nsq u ≤ α * nsq u + (β-α)*form β u := by
    have z := (mul_le_mul_of_nonneg_right (sub_le_sub_right hβ.2 α) hK)
    have y := mul_le_mul_of_nonneg_right (z.trans h.short) hsize.le
    linarith only [y,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hab.le)]
  have w := defect_lower (by have := h.pos; positivity : 0 ≤ α/2) hu
  have g := mul_le_mul_of_nonneg_left w (by have := h.margin; positivity : 0 ≤ (n+3:ℝ)*d)
  linarith only [he,g,mul_lt_mul_of_pos_right hn hsize]

end
end Theory.KitaevPauli.Ring.InverseCone
