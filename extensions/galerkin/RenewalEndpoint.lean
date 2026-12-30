import RenewalChargeBound

/-!
# Sufficient tests for the linearized equation at one radius

The data concern the length transfers of the bounded operators and
quadratic inequalities on finite inputs. Only the second endpoint
needs the odd test.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
noncomputable section

def remainder (e : ℝ) (W u : Series) := derivG e W u - plus e u

variable {a : Row} {e r d M : ℝ} {W : Series} {Φ : Series → Series}

theorem moment_nn {F : Series → Series} (h : Moment r d F) : 0 ≤ d := by
  obtain ⟨_,_,hs,_⟩ := h.kernel
  exact hs.nonneg

theorem linear_growth (hr : 1 < r) (he : e ∈ Set.Icc (0:ℝ) 1)
    (h : Moment r d (remainder e W)) : Growth e r (d+4) W := by
  intro j u b su _ hb
  have hr0 : 0 ≤ r := by linarith
  have hv := (h.bound hr0 hb).add (plus_short he su hb) hr0
  rw [remainder,sub_add_cancel] at hv
  apply hv.enlarge
  linarith [mul_le_mul_of_nonneg_left (J_one j) (mul_nonneg (moment_nn h) hb.nonneg)]

theorem linear_local (hr : 1 < r) (h : Moment r d (remainder e W)) :
    Local r d (derivG e W) := by
  intro j u b hb
  have hh := h.locality (by linarith) j hb
  have htrim (x y : Series) : trim j (x-y) = trim j x-trim j y := by
    funext w
    simp [trim,_root_.mul_sub]
  rw [remainder,remainder,htrim,plus_trim,sub_sub_sub_cancel_right] at hh
  exact hh

/-- The odd test may pay for any subset of the squared coordinates of
the multiplier. Its bounded part has some constant bound B. -/
def OddTest (e r B : ℝ) (a : Row) (Φ : Series → Series) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → grade u = -u →
    ∃ (v : Series) (S : Finset Word), AtMost r (B * amp r u) (v-plus e u) ∧
      a.g * amp r u ^ 2 ≤ pair r (Φ u) v + ∑ w ∈ S, Lengths.point r (Φ u) w

theorem odd_form {B : ℝ} (hr : 1 < r) (he : e ∈ Set.Icc (0:ℝ) 1)
    (hm : Multiplier r Φ) (ht : OddTest e r B a Φ) : OddForm r (B+4) a Φ := by
  intro j u su hu
  obtain ⟨v,S,hv,hp⟩ := ht su hu
  have wu := su.weighted r
  have ht' := hv.add (plus_short he su (amp_ball wu)) (by linarith)
  rw [sub_add_cancel] at ht'
  refine ⟨v,ht'.enlarge ?_,hp.trans (add_le_add_right ((amp_ball (hm.stay wu)).words S) _)⟩
  linarith [mul_le_mul_of_nonneg_left (J_one j) hv.nonneg]

structure Endpoint (e r : ℝ) (W : Series) (a : Row) (Φ : Series → Series) : Prop where
  low : 0 < a.m
  gap : a.m < a.P
  action : Multiplier r Φ
  changes : ∃ D, Moment r D (remainder e W)
  form : ∃ U, Metric r a.m a.P U ∧ EvenForm e r W a Φ U

structure Upper (e r : ℝ) (W : Series) (a : Row) (Φ : Series → Series) : Prop
    extends Endpoint e r W a Φ where
  shifts : ∃ D, Moment r D Φ
  odd : ∃ B, 0 ≤ B ∧ OddTest e r B a Φ

theorem Endpoint.even (h : Endpoint e r W a Φ) (hr : 1 < r) (ha : Ready a M) :
    Even e r M W Φ := by
  obtain ⟨_,hu,he⟩ := h.form
  exact Galerkin.even hr h.low h.gap ha h.action hu he

theorem Endpoint.lower (h : Endpoint e r W a Φ) (hr : 1 < r) (ha : Ready a M) :
    Newton.Lower e r M W := by
  obtain ⟨_,hf⟩ := h.changes
  exact Galerkin.lower hr h.action.toTests (h.even hr ha) (linear_local hr hf)

theorem Upper.solve (h : Upper e r W a Φ) (hr : 1 < r) (ha : Ready a M)
    (he : e ∈ Set.Icc (0:ℝ) 1) (hp : grade W = W) (hw : Weighted r W) :
    SolvesAt e r M W := by
  obtain ⟨_,hf⟩ := h.changes
  obtain ⟨_,hs⟩ := h.shifts
  obtain ⟨B,hb,ho⟩ := h.odd
  exact onto hr hp hw h.action.toTests (linear_growth hr he hf) (h.even hr ha)
    (hs.locality (by linarith)) (Galerkin.odd hr ha.positive (by linarith : 0 ≤ B+4)
      (odd_form hr he h.action ho))

end
end Theory.KitaevCut.Renewal.Galerkin
