import RenewalBall

/-!
# The quadratic remainder of the block equation

All algebra is pointwise on words. Only the sums over initial or final
zeros need convergence hypotheses for additivity.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Filter Topology
noncomputable section

variable {r C D e : ℝ} {f g u v W : Series}

structure Step (u : Series) : Prop where
  even : grade u = u
  empty : u [] = 0

theorem Step.zero : Step 0 := ⟨grade_zero, rfl⟩

theorem Step.add (h : Step u) (k : Step v) : Step (u+v) := by
  exact ⟨by rw [grade_add, h.even, k.even], by simp only [Pi.add_apply, h.empty, k.empty, add_zero]⟩

theorem Step.closed {U : ℕ → Series} (hU : Tendsto U atTop (𝓝 u))
    (hp : ∀ j, Step (U j)) : Step u := by
  constructor
  · have hu := (continuous_grade.tendsto u).comp hU
    exact tendsto_nhds_unique hu (by simpa only [Function.comp_def, fun j => (hp j).even] using hU)
  · exact tendsto_nhds_unique (tendsto_pi_nhds.mp hU [])
      (by simp only [fun j => (hp j).empty]; exact tendsto_const_nhds)

theorem grade_neg (f : Series) : grade (-f) = -grade f := by
  funext w
  simp [grade]

theorem grade_sub (f g : Series) : grade (f-g) = grade f - grade g := by
  rw [sub_eq_add_neg, grade_add, grade_neg, sub_eq_add_neg]

theorem sign_append (a b : Word) : sign (a ++ b) = sign a * sign b := by
  induction a with
  | nil => simp [sign]
  | cons i a h => cases i <;> simp [sign, h]

theorem sign_zeros (k : ℕ) : sign (List.replicate k false) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, sign, ih]

theorem grade_toggle (f : Series) : grade (toggle f) = -toggle (grade f) := by
  apply ext <;> simp [grade, sign, toggle]

theorem grade_charge (e : ℝ) (f : Series) : grade (charge e f) = -charge e (grade f) := by
  funext w
  induction w generalizing f with
  | nil => simp [grade]
  | cons i w ih =>
    have ht := congrFun (grade_toggle (tailAt true f)) w
    rw [grade, Pi.neg_apply] at ht
    cases i
    · have h := ih (tailAt false f)
      rw [grade, Pi.neg_apply] at h
      rw [grade, Pi.neg_apply, charge, charge, sign, tailAt_grade0, grade, sign, _root_.mul_add, h]
      ring
    · have h := ih (tailAt true f)
      rw [grade, Pi.neg_apply] at h
      rw [grade, Pi.neg_apply, charge, charge, sign, tailAt_grade1,
        ← neg_one_smul ℝ (grade _), charge_smul, toggle_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, grade, sign]
      linear_combination h + 2 * ht

theorem grade_left (f : Series) : grade (leftRun f) = leftRun (grade f) := by
  funext w
  simp [grade, leftRun, run, front, sign_append, sign_zeros, tsum_mul_left]

theorem grade_right (e : ℝ) (f : Series) :
    grade (rightRun e f) = rightRun e (grade f) := by
  have hp : grade (proj f) = proj (grade f) := by
    unfold proj
    rw [grade_add, grade_smul, grade_empty, grade_nil]
    congr 1
    funext w
    simp [grade, endOne]
  have hb : grade (run back f) = run back (grade f) := by
    funext w
    simp [grade, run, back, sign_append, sign_zeros, tsum_mul_left]
  rw [rightRun, rightRun, grade_add, grade_smul, grade_smul, hp, hb]

theorem grade_strip (f : Series) : grade (stripRight f) = -stripRight (grade f) := by
  funext w
  simp [grade, stripRight, sign_append, sign]

theorem grade_tail (f : Series) : grade (tailAt true f) = -tailAt true (grade f) := by
  rw [tailAt_grade1, neg_neg]

def base (e : ℝ) (f : Series) : Series :=
  plus e f + stripRight (rightRun e f) - (2:ℝ) • (f ⋆ᵣ y) - e • tailAt true (leftRun f)

def bil (e : ℝ) (u v : Series) : Series :=
  e • (u ⋆ᵣ y ⋆ᵣ leftRun v) - rightRun e u ⋆ᵣ y ⋆ᵣ v - (2:ℝ) • (u ⋆ᵣ y ⋆ᵣ x ⋆ᵣ v)

def derivG (e : ℝ) (W u : Series) : Series :=
  base e u + bil e W u + bil e u W

theorem G_eq (e : ℝ) (f : Series) : G e f = base e f + bil e f f := by
  unfold G equation base bil
  abel


theorem base_odd (e : ℝ) (h : grade f = f) : grade (base e f) = -base e f := by
  unfold base plus
  simp only [grade_sub, grade_add, grade_smul, grade_mul, grade_charge, grade_toggle,
    grade_strip, grade_tail, grade_right, grade_left, grade_y, h, mul_neg]
  module

theorem bil_odd (e : ℝ) (h : grade u = u) (k : grade v = v) : grade (bil e u v) = -bil e u v := by
  unfold bil
  simp only [grade_sub, grade_smul, grade_mul, grade_right, grade_left, grade_y,
    grade_x, h, k, mul_neg, neg_mul]
  module

theorem G_odd (e : ℝ) (h : grade f = f) : grade (G e f) = -G e f := by
  rw [G_eq, grade_add, base_odd e h, bil_odd e h h, neg_add]

theorem derivG_odd (e : ℝ) (h : grade W = W) (k : Step u) :
    grade (derivG e W u) = -derivG e W u := by
  unfold derivG
  rw [grade_add, grade_add, base_odd e k.even, bil_odd e h k.even, bil_odd e k.even h,
    neg_add, neg_add]

theorem left_add (hf : Decays f) (hg : Decays g) : leftRun (f+g) = leftRun f + leftRun g := by
  funext w
  exact (run_summable hf (op := front) (fun k n => size_front n f k) w).tsum_add
    (run_summable hg (op := front) (fun k n => size_front n g k) w)

theorem right_add (e : ℝ) (hf : Decays f) (hg : Decays g) :
    rightRun e (f+g) = rightRun e f + rightRun e g := by
  have hb : run back (f+g) = run back f + run back g := by
    funext w
    exact (run_summable hf (op := back) (fun k n => size_back n f k) w).tsum_add
      (run_summable hg (op := back) (fun k n => size_back n g k) w)
  unfold rightRun proj
  rw [endOne_add, Pi.add_apply, add_smul, hb]
  module

theorem base_add (e : ℝ) (hf : Decays f) (hg : Decays g) :
    base e (f+g) = base e f + base e g := by
  have hstrip (a b : Series) : stripRight (a+b) = stripRight a + stripRight b := rfl
  unfold base plus
  rw [charge_add, toggle_add, right_add e hf hg, left_add hf hg, add_mul, tailAt_add, hstrip]
  module

theorem bil_left (e : ℝ) (v : Series) (hf : Decays f) (hg : Decays g) :
    bil e (f+g) v = bil e f v + bil e g v := by
  simp only [bil, right_add e hf hg, add_mul]
  module

theorem bil_right (e : ℝ) (u : Series) (hf : Decays f) (hg : Decays g) :
    bil e u (f+g) = bil e u f + bil e u g := by
  simp only [bil, left_add hf hg, mul_add]
  module

theorem derivG_add (e : ℝ) (W : Series) (hf : Decays f) (hg : Decays g) :
    derivG e W (f+g) = derivG e W f + derivG e W g := by
  unfold derivG
  rw [base_add e hf hg, bil_left e W hf hg, bil_right e W hf hg]
  abel

theorem derivG_change (e : ℝ) (u : Series) (hf : Decays f) (hg : Decays g) :
    derivG e (f+g) u = derivG e f u + (bil e g u + bil e u g) := by
  unfold derivG
  rw [bil_left e u hf hg, bil_right e u hf hg]
  abel

theorem taylor (e : ℝ) (hW : Decays W) (hu : Decays u) :
    G e (W+u) = G e W + derivG e W u + bil e u u := by
  rw [G_eq, G_eq, base_add e hW hu, bil_left e _ hW hu,
    bil_right e W hW hu, bil_right e u hW hu]
  unfold derivG
  abel

theorem derivG_zero (e : ℝ) (W : Series) : derivG e W 0 = 0 := by
  have hd := (AtMost.zero 2 (le_refl 0)).weighted.decay (by norm_num)
  have h := derivG_add e W hd hd
  rw [zero_add] at h
  exact (add_left_cancel (show derivG e W 0 + derivG e W 0 = derivG e W 0 + 0 by
    rw [← h, add_zero]))

theorem bil_limit (e : ℝ) {U V : ℕ → Series} (hr : 1 < r)
    (hU : ∀ j, Within r C (U j)) (hV : ∀ j, Within r D (V j))
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun j => bil e (U j) (V j)) atTop (𝓝 (bil e u v)) := by
  have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  have h1 : Tendsto (fun j => leftRun (V j)) atTop (𝓝 (leftRun v)) :=
    run_limit (op := front) (fun k => continuous_pi fun _ => continuous_apply _)
      (fun k n f => size_front n f k) hr hV hv
  have h2 : Tendsto (fun j => rightRun e (U j)) atTop (𝓝 (rightRun e u)) :=
    (tendsto_const_nhds.smul ((continuous_proj.tendsto u).comp hu)).add
      (tendsto_const_nhds.smul (run_limit (op := back)
        (fun k => continuous_pi fun _ => continuous_apply _)
        (fun k n f => size_back n f k) hr hU hu))
  exact ((tendsto_const_nhds.smul (product_limit hu (product_limit hy h1)) (c := e)).sub
    (product_limit h2 (product_limit hy hv))).sub
      (tendsto_const_nhds.smul (product_limit hu (product_limit hy (product_limit hx hv))))

theorem derivG_limit (e : ℝ) {U : ℕ → Series} (hr : 1 < r)
    (hw : AtMost r C W) (hU : ∀ j, AtMost r D (U j))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun j => derivG e W (U j)) atTop (𝓝 (derivG e W u)) := by
  have g (v : Series) (hb : AtMost r D v) : derivG e W v = G e (W+v) - G e W - bil e v v := by
    rw [taylor e (hw.weighted.decay hr) (hb.weighted.decay hr)]
    abel
  have h0 : 0 ≤ r := by linarith
  have ht := equation_limit e hr (fun j => ((hw.add (hU j) h0)).within)
    (tendsto_const_nhds.add hu)
  simp only [fun j => g _ (hU j), g _ (AtMost.closed hu hU)]
  exact (ht.sub tendsto_const_nhds).sub
    (bil_limit e hr (fun j => (hU j).within) (fun j => (hU j).within) hu hu)

end
end Theory.KitaevCut.Renewal
