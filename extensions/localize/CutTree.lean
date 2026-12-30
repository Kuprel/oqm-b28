import CutDirection

/-!
# A weighted path bound from a rooted tree

The data consist of a parent pointer, depth and total mass below each
vertex. Each assumption can be checked in a single pass over the vertices.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {w : ι → ℝ} {L K : ℝ} {o : ι}

/-- Mass at a vertex includes the vertex itself. -/
structure Flow (M : Matrix ι ι ℝ) (w : ι → ℝ) (L K : ℝ) (o : ι) where
  parent : ι → ι
  depth : ι → ℕ
  mass : ι → ℝ
  height : ∀ i, (depth i : ℝ) ≤ L
  depth_zero : ∀ i, depth i = 0 ↔ i = o
  same : parent o = o
  step : ∀ i, i ≠ o → depth i = depth (parent i) + 1
  nonneg : ∀ i, 0 ≤ mass i
  update : ∀ i, mass i = w i ^ 2 +
    ∑ j, if j ≠ o ∧ parent j = i then mass j else 0
  load : ∀ i, i ≠ o → mass i ≤ K * (-(M i (parent i))) * w i * w (parent i)

theorem Flow.balance (v : Flow M w L K o) (g : ι → ℝ) (hg : g o = 0) :
    ∑ i, w i ^ 2 * g i = ∑ i, v.mass i * (g i - g (v.parent i)) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [eq_sub_iff_add_eq]
  have h : ∑ i, v.mass i * g (v.parent i) =
      ∑ i, (∑ j, if j ≠ o ∧ v.parent j = i then v.mass j else 0) * g i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = o
    · subst i
      simp [v.same,hg]
    · simp [hi]
  rw [h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul,← v.update]

private theorem path_step (x y s : ℝ) (hs : 0 < s) :
    (x+y)^2/(s+1) ≤ x^2/s + y^2 := by
  field_simp
  nlinarith [sq_nonneg (s*y-x)]

def Flow.ratio (v : Flow M w L K o) (f : ι → ℝ) (i : ι) : ℝ :=
  (f i - f o)^2 / (v.depth i : ℝ)

theorem Flow.diff (v : Flow M w L K o) (f : ι → ℝ) (i : ι) :
    v.ratio f i - v.ratio f (v.parent i) ≤ (f i - f (v.parent i))^2 := by
  by_cases hi : i = o
  · simp [hi,v.same]
  rw [sub_le_iff_le_add',ratio,ratio,v.step i hi,Nat.cast_add,Nat.cast_one]
  by_cases hp : v.parent i = o
  · simp [hp,(v.depth_zero o).2 rfl]
  have hd : 0 < (v.depth (v.parent i) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt (v.depth_zero _).1 hp)
  have h := path_step (f (v.parent i) - f o) (f i - f (v.parent i)) _ hd
  rwa [show f (v.parent i) - f o + (f i - f (v.parent i)) = f i - f o by ring] at h

theorem Flow.path (v : Flow M w L K o) (f : ι → ℝ) :
    ∑ i, w i^2 * (f i - f o)^2 ≤ L * ∑ i, v.mass i * (f i - f (v.parent i))^2 := by
  have hl : 0 ≤ L := le_trans (by positivity) (v.height o)
  calc
    _ ≤ L * ∑ i, w i ^ 2 * v.ratio f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = o
      · simp [hi,ratio]
      have hd : 0 < (v.depth i : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt (v.depth_zero _).1 hi)
      rw [mul_left_comm,ratio]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← mul_div_assoc,le_div_iff₀ hd,mul_comm L]
      exact mul_le_mul_of_nonneg_left (v.height _) (sq_nonneg _)
    _ ≤ _ := by
      rw [v.balance _ (by simp [ratio])]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (v.diff f i) (v.nonneg i)) hl

def arc (M : Matrix ι ι ℝ) (w f : ι → ℝ) (i j : ι) : ℝ :=
  -M i j * w i * w j * (f i - f j)^2

omit [Fintype ι] in
theorem arc_nonneg (hn : Neg M) (hw : ∀ i, 0 < w i) (f : ι → ℝ) (i j : ι) :
    0 ≤ arc M w f i j := by
  by_cases h : i=j
  · simp [h,arc]
  unfold arc
  exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hn _ _ h))
    (hw i).le) (hw j).le) (sq_nonneg _)

theorem Flow.bound (v : Flow M w L K o) (hn : Neg M) (hw : ∀ i, 0 < w i)
    (hk : 0 ≤ K) (f : ι → ℝ) :
    ∑ i, w i^2 * (f i - f o)^2 ≤ L * K * ∑ i, ∑ j, arc M w f i j := by
  have hl : 0 ≤ L := le_trans (by positivity) (v.height o)
  refine (v.path f).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hl
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => arc_nonneg hn hw f i j) (Finset.mem_univ (v.parent i))) hk)
  by_cases h : i = o
  · simp [arc,h,v.same]
  unfold arc
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v.load i h) (sq_nonneg _)

end
end Theory.KitaevCut.Localization
