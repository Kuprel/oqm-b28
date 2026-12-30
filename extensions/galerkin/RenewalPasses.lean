import RenewalSection

/-!
# A two-cutoff argument for surjectivity

The raw residuals on the growing trial spaces need not be bounded.
One cutoff makes them bounded and makes their tested values small.
A second cutoff, kept fixed during passage to the limit, forces every
coefficient of the limiting residual to vanish.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Filter Topology
noncomputable section

/-- Commuting a length taper past an operator costs at most its slope
times a constant. The charge itself commutes exactly. -/
def Local (r D : ℝ) (Φ : Series → Series) : Prop :=
  ∀ (j : ℕ) {u : Series} {b : ℝ}, AtMost r b u →
    AtMost r (D*b / J j^2) (Φ (trim j u) - trim j (Φ u))

/-- On the odd space a finite input is bounded by a constant times
the square root of the number of lengths times the norm of its image. -/
def Odd (r L : ℝ) (Φ : Series → Series) : Prop :=
  ∀ {j : ℕ} {u : Series} {b : ℝ}, Short j u → grade u = -u →
    AtMost r b (Φ u) → AtMost r (L * J j * b) u

/-- Charge growth on a finite set of lengths. -/
def Growth (e r C : ℝ) (W : Series) : Prop :=
  ∀ {j : ℕ} {u : Series} {b : ℝ}, Short j u → Step u → AtMost r b u →
    AtMost r (C * J j * b) (derivG e W u)

variable {r D L e C b c M : ℝ} {Φ : Series → Series} {g W : Series} {j : ℕ}

theorem first_pass (hl : Local r D Φ) (ho : Odd r L Φ)
    (hg : grade g = -g) (hb : AtMost r (b*J j) g) (hz : trim j (Φ g) = 0) :
    AtMost r (L*(D*b)) (trim j g) ∧ AtMost r (D*b / J j) (Φ (trim j g)) := by
  have hp := J_pos j
  have hh := hl j hb
  rw [hz, sub_zero, show D*(b*J j)/J j^2 = D*b/J j by field_simp] at hh
  have h1 := ho (trim_short j _) (trim_odd j hg) hh
  rw [show L * J j * (D*b/J j) = L*(D*b) by field_simp] at h1
  exact ⟨h1,hh⟩

theorem second_pass (hr : 1 < r) (hl : Local r D Φ) (ho : Odd r L Φ)
    (hg : grade g = -g) (hb : AtMost r b g) (hc : AtMost r c (Φ g)) (k : ℕ) :
    AtMost r (L*(D*b)/J k + L*J k*c) (trim k g) := by
  have hp := J_pos k
  have h := (hl k hb).add (trim_bound k hc) (by linarith)
  rw [sub_add_cancel] at h
  have hy := ho (trim_short k _) (trim_odd k hg) h
  rw [show L*J k*(D*b/J k^2+c) = L*(D*b)/J k + L*J k*c by field_simp] at hy
  exact hy

theorem weak_zero (hr : 1 < r) (hl : Local r D Φ) (ho : Odd r L Φ)
    {G : ℕ → Series} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto G atTop (𝓝 g)) (hg : ∀ i, grade (G i) = -G i)
    (hb : ∀ i, AtMost r (b*J (φ i)) (G i)) (hz : ∀ i, trim (φ i) (Φ (G i)) = 0) :
    g = 0 := by
  have hf := fun i => first_pass hl ho (hg i) (hb i) (hz i)
  have hm (k : ℕ) : AtMost r (L*(D*(L*(D*b))) / J k) (trim k g) := by
    have ht := trim_limit k (trim_along hφ hlim)
    have he := (tendsto_const_nhds (x := L*(D*(L*(D*b))) / J k)).add
      (((inv_limit (D*b)).comp hφ).const_mul (L * J k))
    rw [show L * J k * 0 = 0 by simp, add_zero] at he
    exact ball_limit ht he fun i => second_pass hr hl ho (trim_odd (φ i) (hg i))
      (hf i).1 (hf i).2 k
  exact ball_zero hr (ball_limit (trim_along tendsto_id
    (tendsto_const_nhds (x := g))) (inv_limit _) hm)

theorem Growth.onFinite (hg : Growth e r C W) : OnFinite e r W := by
  intro j u su hu
  obtain ⟨_,hb⟩ := (su.weighted r).bounded
  exact (hg su hu hb).weighted

theorem onto (hr : 1 < r) (hp : grade W = W) (hw : Weighted r W)
    (ht : Tests r Φ) (hg : Growth e r C W) (he : Even e r M W Φ)
    (hl : Local r D Φ) (ho : Odd r L Φ) : SolvesAt e r M W := by
  intro c h hh hb
  obtain ⟨_,bw⟩ := hw.bounded
  choose U su hu bu hz using finite_solve hr hp ht hg.onFinite he hh hb
  obtain ⟨u,φ,hφ,hu',_⟩ := compact_subseq hr (fun j => (bu j).within)
  refine ⟨u, Step.closed hu' (fun i => hu (φ i)), AtMost.closed hu' (fun i => bu (φ i)), ?_⟩
  have heq := tendsto_const_nhds (x := h) |>.add (derivG_limit e hr bw (fun i => bu (φ i)) hu')
  apply weak_zero (b := c+C*(M*c)) hr hl ho hφ.tendsto_atTop heq _ _ (fun i => hz (φ i))
  · intro i
    simp only [grade_add, hh, derivG_odd e hp (hu (φ i)), neg_add]
  · intro i
    apply (hb.add (hg (su (φ i)) (hu (φ i)) (bu (φ i))) (by linarith)).enlarge
    linarith [mul_le_mul_of_nonneg_left (J_one (φ i)) hb.nonneg]

end
end Theory.KitaevCut.Renewal.Galerkin
