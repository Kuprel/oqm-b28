import RenewalNormLimit

/-!
# Passing the multiplier identities to the limit

We use symmetry, parity and bounds on the quadratic form only on
inputs with a finite length cutoff. Regularity handles the limits.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Filter Topology
noncomputable section

variable {r m P : ℝ} {U V : ℕ → Series} {u v : Series} {F : Series → Series}

theorem NormLimit.coefficients (h : NormLimit r U u) (hr : 1 < r) :
    Tendsto U atTop (𝓝 u) := by
  obtain ⟨c,hc,he⟩ := h.error
  rw [tendsto_pi_nhds]
  intro w
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ hc
  intro j
  rw [Real.dist_eq]
  exact (he j).coeff hr w

theorem NormLimit.pairs (h : NormLimit r U u) (g : NormLimit r V v) (hr : 1 < r) :
    Tendsto (fun j => pair r (U j) (V j)) atTop (𝓝 (pair r u v)) := by
  obtain ⟨c,hc,he⟩ := h.error
  obtain ⟨d,hd,hf⟩ := g.error
  obtain ⟨A,ha⟩ := h.limit.bounded
  obtain ⟨B,hb⟩ := g.limit.bounded
  have ht : Tendsto (fun j => c j * (d j + B) + A*d j) atTop (𝓝 0) := by
    simpa using (hc.mul (hd.add_const B)).add (hd.const_mul A)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro j
  have hj := (hf j).add hb (by linarith)
  rw [sub_add_cancel] at hj
  rw [Real.dist_eq, show pair r (U j) (V j) - pair r u v =
    pair r (U j-u) (V j) + pair r u (V j-v) by
      rw [sub_pair (h.each j) h.limit (g.each j),pair_sub h.limit (g.each j) g.limit]
      abel]
  exact (abs_add_le ..).trans (add_le_add (pair_abs (he j) hj) (pair_abs ha (hf j)))

def Symmetric (r : ℝ) (F : Series → Series) :=
  ∀ {j : ℕ} {u v : Series}, Short j u → Short j v → pair r (F u) v = pair r u (F v)

def Exchanges (F : Series → Series) :=
  ∀ {j : ℕ} {u : Series}, Short j u → grade u = -u → Step (F u)

def Window (r m P : ℝ) (F : Series → Series) :=
  ∀ {j : ℕ} {u : Series}, Short j u →
    m * pair r u u ≤ pair r (F u) u ∧ pair r (F u) u ≤ P * pair r u u

theorem Regular.sym (h : Regular r F) (hr : 1 < r) (hs : Symmetric r F)
    (hu : Weighted r u) (hv : Weighted r v) : pair r (F u) v = pair r u (F v) := by
  have ha := cut_limit hu
  have hb := cut_limit hv
  have hl := (ha.map hr h).pairs hb hr
  have hh := ha.pairs (hb.map hr h) hr
  exact tendsto_nhds_unique hl (hh.congr
    (fun j => (hs (cut_short u j) (cut_short v j)).symm))

theorem Regular.step (h : Regular r F) (hr : 1 < r) (hs : Exchanges F)
    (hu : Weighted r u) (h0 : grade u = -u) : Step (F u) :=
  Step.closed (((cut_limit hu).map hr h).coefficients hr)
    (fun j => hs (cut_short u j) (cut_grade h0 j))

theorem Regular.window (h : Regular r F) (hr : 1 < r) (hw : Window r m P F)
    (hu : Weighted r u) : m * pair r u u ≤ pair r (F u) u ∧ pair r (F u) u ≤ P * pair r u u := by
  have hc := cut_limit hu
  have hl := (hc.map hr h).pairs hc hr
  have hh := hc.pairs hc hr
  exact ⟨le_of_tendsto_of_tendsto' (hh.const_mul m) hl (fun j => (hw (cut_short u j)).1),
    le_of_tendsto_of_tendsto' hl (hh.const_mul P) (fun j => (hw (cut_short u j)).2)⟩

end
end Theory.KitaevCut.Renewal.Transfer
