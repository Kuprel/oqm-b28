import InsetStrictGainShort
import InsetReaderComplete

/-!
# The difference model on the product space
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable (W : Model E) (V : Model F)

def difference : Model (E × F) where
  T e := (W.T e).prodMap (V.T e)
  a := (W.a,-V.a)
  b := W.b.coprod V.b
  p := (W.p,-V.p)
  q := W.q.coprod V.q

theorem read_pair (x : E) (y : F) (w : Word) :
    (difference W V).read (x,y) (difference W V).b w =
      W.read x W.b w + V.read y V.b w := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih => exact ih (W.T i x) (V.T i y)

theorem pair_series : (difference W V).W = W.W - V.W := by
  ext w
  change (difference W V).read (W.a,-V.a) (difference W V).b w =
    W.read W.a W.b w - V.read V.a V.b w
  rw [read_pair,show -V.a = (-1:ℝ) • V.a by simp,V.read_smul]
  simp [sub_eq_add_neg]

variable {W V}

theorem pair_ends (hw : W.Ends) (hv : V.Ends) : (difference W V).Ends := by
  constructor
  · refine Prod.ext hw.left ?_
    change -V.p - V.T false (-V.p) = -V.a
    rw [map_neg,← hv.left]
    abel
  · apply LinearMap.ext
    intro x
    have h₁ := LinearMap.congr_fun hw.right x.1
    have h₂ := LinearMap.congr_fun hv.right x.2
    change W.q x.1 - W.q (W.T false x.1) = W.b x.1 at h₁
    change V.q x.2 - V.q (V.T false x.2) = V.b x.2 at h₂
    change W.q x.1 + V.q x.2 - (W.q (W.T false x.1) + V.q (V.T false x.2)) =
      W.b x.1 + V.b x.2
    linarith

theorem pair_cert {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s)
    {b : Column E} {c : Column F} (hb : Certified s W.step b) (hc : Certified s V.step c) :
    Certified r (difference W V).step (b.coprod c) := by
  obtain ⟨X,x⟩ := hb
  obtain ⟨Y,y⟩ := hc
  refine ⟨fun z => 2*(X z.1 + Y z.2),fun z => by have := x.nn z.1; have := y.nn z.2; positivity,?_⟩
  intro z
  have a := x.step z.1
  have d := y.step z.2
  unfold push at a d
  let h := X (W.step false z.1) + Y (V.step false z.2)
  let k := X (W.step true z.1) + Y (V.step true z.2)
  have hp : 0 ≤ 2*h+2*k := by
    have := x.nn (W.step false z.1)
    have := x.nn (W.step true z.1)
    have := y.nn (V.step false z.2)
    have := y.nn (V.step true z.2)
    unfold h k
    positivity
  change (b z.1 + c z.2)^2 + r^2 * (2*h + 2*k) ≤ 2*(X z.1 + Y z.2)
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hs 2) hp
  unfold h k at hsq ⊢
  linarith only [a,d,hsq,sq_nonneg (b z.1-c z.2)]

theorem pair_stable {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s)
    (hw : W.Stable s) (hv : V.Stable s) : (difference W V).Stable r :=
  ⟨pair_cert hr hs hw.main hv.main, pair_cert hr hs hw.last hv.last⟩

theorem stable [FiniteDimensional ℝ E] {r : ℝ} (h : W.Contraction r) : W.Stable r := by
  obtain ⟨_,_,ht,hc⟩ := h
  exact Model.stable ht hc

end
end Theory.KitaevCut.Inset.Machine.StrictGain
