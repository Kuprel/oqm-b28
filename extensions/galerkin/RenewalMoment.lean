import RenewalSchur

/-!
# A first moment in the change of length

Subtract the taper value at the output length from every input.
The Lipschitz estimate then costs the first moment of the kernel
which bounds transfers between lengths.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Filter Topology Finset
noncomputable section

def stepSize (m n : ℕ) := 1 + |(m:ℝ) - n|

theorem step_one (m n : ℕ) : 1 ≤ stepSize m n :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem ramp_lip (j m n : ℕ) :
    |ramp j n-ramp j m| ≤ (1 / J j^2)*stepSize m n := by
  have hp := J_pos j
  have h0 : |(1-(n:ℝ)/J j^2)-(1-(m:ℝ)/J j^2)| ≤ (1 / J j^2)*stepSize m n := by
    rw [show (1-(n:ℝ)/J j^2)-(1-(m:ℝ)/J j^2) = ((m:ℝ)-n)/J j^2 by ring,
      abs_div, abs_of_pos (by positivity : 0 < J j^2)]
    unfold stepSize
    field_simp
    linarith
  have hn := abs_nonneg ((1-(n:ℝ)/J j^2)-(1-(m:ℝ)/J j^2))
  have hl := abs_le.mp h0
  unfold ramp
  rw [abs_le]
  cases le_total 0 (1-(n:ℝ)/J j^2) with
  | inl h => rw [max_eq_right h]; cases le_total 0 (1-(m:ℝ)/J j^2) with
    | inl g => rw [max_eq_right g]; exact hl
    | inr g => rw [max_eq_left g]; constructor <;> linarith
  | inr h => rw [max_eq_left h]; cases le_total 0 (1-(m:ℝ)/J j^2) with
    | inl g => rw [max_eq_right g]; constructor <;> linarith
    | inr g => rw [max_eq_left g]; constructor <;> linarith

/-- A kernel bound on each output level with a finite first moment. -/
structure Moment (r D : ℝ) (F : Series → Series) : Prop where
  linear : ∀ {u v} (a : ℝ), Weighted r u → Weighted r v →
    F (u-a • v) = F u-a • F v
  kernel : ∃ k : Table, (∀ m n, 0 ≤ k m n) ∧
    Sums D (fun m n => k m n*stepSize m n) ∧
    ∀ {u}, Weighted r u → ∀ m, levelNorm r (F u) m ≤ ∑' n, k m n * levelNorm r u n

variable {r D c : ℝ} {u v : Series} {F : Series → Series}

theorem level_eq {n : ℕ} (he : ∀ w : Word, w.length = n → u w = v w) :
    levelNorm r u n = levelNorm r v n := by
  have hl : layer n u = layer n v := by
    funext w
    exact he _ (word_length _ _)
  unfold levelNorm size mass
  rw [hl]

theorem level_diff (r a : ℝ) (j n : ℕ) (u : Series) :
    levelNorm r (trim j u - a • u) n = |ramp j n-a| * levelNorm r u n := by
  have h : levelNorm r (trim j u - a • u) n = levelNorm r ((ramp j n-a) • u) n := by
    apply level_eq
    intro w hw
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, trim, hw]
    ring
  rw [h, levelNorm, levelNorm, size_smul]
  ring

theorem weaker {k : Table} (hn : ∀ m n, 0 ≤ k m n)
    (h : Sums D (fun m n => k m n*stepSize m n)) : Sums D k :=
  h.le hn (fun m n => le_mul_of_one_le_right (hn _ _) (step_one m n))

theorem Moment.bound (h : Moment r D F) (hr : 0 ≤ r)
    (hb : AtMost r c u) : AtMost r (D*c) (F u) := by
  obtain ⟨k,hn,hs,hf⟩ := h.kernel
  exact (weaker hn hs).schur hr hb (hf hb.weighted)

theorem Moment.locality (h : Moment r D F) (hr : 0 ≤ r) : Local r D F := by
  obtain ⟨k,hn,hs,hf⟩ := h.kernel
  intro j u b hb
  have hp := J_pos j
  have he := hs.scale (show 0 ≤ 1 / J j^2 by positivity)
  rw [show D*b/J j^2 = (1/J j^2)*D*b by ring]
  apply he.schur hr hb
  intro m
  let v := trim j u - ramp j m • u
  have ht := (trim_bound j hb).weighted
  have hw : Weighted r v := wsub hr ht (hb.weighted.smul _)
  have hy : levelNorm r (F (trim j u) - trim j (F u)) m = levelNorm r (F v) m := by
    unfold v
    rw [h.linear _ ht hb.weighted]
    apply level_eq
    intro w hw'
    simp [trim, hw']
  rw [hy]
  apply le_trans (hf hw m)
  obtain ⟨_,bv⟩ := hw.bounded
  refine Summable.tsum_le_tsum ?_ ((weaker hn hs).dot (level_nonneg hr v) bv.within m)
    (he.dot (level_nonneg hr u) hb.within m)
  intro n
  unfold v
  rw [level_diff]
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ramp_lip j m n) (level_nonneg hr u n)) (hn m n)
  linarith

end
end Theory.KitaevCut.Renewal.Galerkin
