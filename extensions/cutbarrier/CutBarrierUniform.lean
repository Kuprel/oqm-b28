import CutBarrierChange

/-!
# Six signed vector products suffice for the test
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

variable {M m : ℝ}

structure Uniform (c d M m : ℝ) (w y z : Cube n → ℝ) : Prop where
  radius : 0 < d
  low : d ≤ c
  high : c+d ≤ 1
  margin : 0 < m
  cap : m ≤ M
  anchor : 0 < w (vac n)
  fixed : z (vac n) = 0
  box : ∀ i, 0 ≤ z i ∧ z i ≤ w i ∧ w i ≤ M
  room : ∀ i, (n+1:ℝ)*z i < m
  slope0 : ∀ i, m ≤ slope 0 w y i
  slope1 : ∀ i, m ≤ slope 1 w y i
  error : ∀ i, |(D c n *ᵥ w) i| < d*m
  gap : ∀ i, i ≠ vac n → 18*(n+1:ℝ)^2*d*M < sqAt c z i

theorem Uniform.window (h : Uniform c d M m w y z) : Window c d w y := by
  exact ⟨h.radius, fun i => (h.error i).trans_le
    (mul_le_mul_of_nonneg_left (h.slope0 i) h.radius.le), fun i => (h.error i).trans_le
    (mul_le_mul_of_nonneg_left (h.slope1 i) h.radius.le)⟩

theorem Uniform.signs (h : Uniform c d M m w y z)
    (hk : |k| ≤ 1) (he : |k-c| ≤ d) : EndSigns k d w z := by
  have hM := h.margin.trans_le h.cap
  have hd := h.radius
  have hc : |c| ≤ 1 := by rw [abs_of_pos (hd.trans_le h.low)]; linarith [h.high]
  have lo (i : Cube n) : |(w-z) i| ≤ 2*M := by
    obtain ⟨a,b,f⟩ := h.box i
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith
  have hi (i : Cube n) : |(w+z) i| ≤ 2*M := by
    obtain ⟨a,b,f⟩ := h.box i
    rw [Pi.add_apply,abs_le]
    constructor <;> linarith
  have e (i : Cube n) : |(D c n *ᵥ w) i| ≤ d*M :=
    (h.error i).le.trans (mul_le_mul_of_nonneg_left h.cap hd.le)
  intro i hne
  have left : sqAt c (w-z) i = sqAt c w i - sqAt c z i := by
    simp [sqAt,mulVec_sub]
  have right : sqAt c (w+z) i = sqAt c w i + sqAt c z i := by
    simp [sqAt,mulVec_add]
  have hp : 0 ≤ (n+1:ℝ)^2*d*M := by positivity
  have ha := abs_le.mp (value_le hM.le hd hc e i)
  constructor
  · have hb := (abs_le.mp (change_le hM.le lo hc hk he i)).2
    linarith only [h.gap i hne,ha.2,hb,left,hp]
  · have hb := (abs_le.mp (change_le hM.le hi hc hk he i)).1
    have hq : d^2 * (n+1:ℝ) * (w+z) i ≤ 2 * (n+1:ℝ)^2 * d * M := by
      have e1 : d^2 ≤ d * (n+1:ℝ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith [h.low,h.high,Nat.cast_nonneg (α:=ℝ) n]) hd.le
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hi i))
        (by positivity : 0 ≤ d^2 * (n+1:ℝ))).trans ?_
      have hr := mul_le_mul_of_nonneg_right e1 (show 0 ≤ (n+1:ℝ)*(2*M) by positivity)
      linarith only [hr]
    linarith only [h.gap i hne,ha.1,hb,right,hp,hq]

theorem Uniform.test (h : Uniform c d M m w y z) : Test c d w y z := by
  have hd := h.radius
  have he := h.low
  have hb := h.high
  have hl : |c-d| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hr : |c+d| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  refine ⟨h.window,h.anchor,h.fixed,?_,h.signs hl (abs_le.mpr (by constructor <;> linarith)),
    h.signs hr (abs_le.mpr (by constructor <;> linarith)),?_⟩
  · intro i
    obtain ⟨a,b,_⟩ := h.box i
    rw [Pi.add_apply,Pi.sub_apply]
    constructor <;> linarith
  · intro x hx i
    obtain ⟨j,_,hj⟩ := univ.exists_max_image z univ_nonempty
    have hm := (dir_le (u := x) (fun l => (hx l).trans (hj l (mem_univ l))) i).trans_lt (h.room j)
    exact ⟨hm.trans_le (h.slope0 i),hm.trans_le (h.slope1 i)⟩

end
end Theory.KitaevCut.Barrier
