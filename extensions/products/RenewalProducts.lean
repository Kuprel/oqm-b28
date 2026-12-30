import RenewalConvolution

/-!
# From the two run estimates to the quadratic bounds

Center both run operators at 0.6. This does not change the bilinear map.
The two terms can now be estimated in opposite orientations, using either
one larger radius or two.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Separator
open Finset
noncomputable section

def frontMap (e : ℝ) (v : Series) :=
  e • leftRun v - (2:ℝ) • (x ⋆ᵣ v) - (0.6:ℝ) • v

def backMap (e : ℝ) (u : Series) :=
  rightRun e u - (0.6:ℝ) • u

theorem centered (e : ℝ) (u v : Series) :
    bil e u v = u ⋆ᵣ y ⋆ᵣ frontMap e v - backMap e u ⋆ᵣ y ⋆ᵣ v := by
  simp only [frontMap, backMap, bil, mul_sub, sub_mul, smul_mul, mul_smul]
  abel

/-- The estimates on the one-sided runs in Section 20. -/
structure RunEstimates (e F H : ℝ) : Prop where
  first : ∀ {s b v}, s ∈ Set.Icc (1.0125:ℝ) 1.01325 → Step v → AtMost s b v →
    RunBall s (F*b) (frontMap e v)
  second : ∀ {s a u}, s ∈ Set.Icc (1.0125:ℝ) 1.01325 → Step u → AtMost s a u →
    RunBall s (H*a) (reflected (backMap e u))

variable {e F H B s t a b r d : ℝ} {u v : Series}

def Allowed (r s t d : ℝ) : Prop :=
  ∀ w, ∑ p ∈ eligible w, amount (r/s) (r/t) p ≤ d^2

theorem bil_bound (h : RunEstimates e F H) (hc : 1.01325*(F+H) ≤ B)
    (hr : r ∈ Set.Icc (1.0125:ℝ) 1.01325)
    (hs : s ∈ Set.Icc (1.0125:ℝ) 1.01325) (ht : t ∈ Set.Icc (1.0125:ℝ) 1.01325)
    (hd : 0 ≤ d) (hp : Step u) (hq : Step v) (hu : AtMost s a u) (hv : AtMost t b v)
    (h1 : Allowed r s t d) (h2 : Allowed r t s d) :
    AtMost r (B*d*a*b) (bil e u v) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hs0 : 0 < s := by linarith [hs.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have ha := hu.nonneg
  have hb := hv.nonneg
  have hh := h.first ht hq hv
  have hk := h.second hs hp hu
  have hleft := separate hr0 hs0 ht0 hd hp.even hu hh h1
  have hg : grade (reflected v) = reflected v := by rw [grade_reflected, hq.even]
  have hright := (separate hr0 ht0 hs0 hd hg hv.reflected hk h2).reflected
  rw [reverse_concat, reflected_twice, reflected_twice] at hright
  rw [centered, sub_eq_add_neg]
  apply (hleft.add hright.neg hr0.le).enlarge
  calc
    _ = r*(d*a*(F*b) + d*b*(H*a)) := by ring
    _ ≤ 1.01325*(d*a*(F*b) + d*b*(H*a)) :=
      mul_le_mul_of_nonneg_right hr.2 (add_nonneg (mul_nonneg (by positivity) hh.nonneg)
        (mul_nonneg (by positivity) hk.nonneg))
    _ = 1.01325*(F+H)*d*a*b := by ring
    _ ≤ _ := by gcongr

theorem allowed (hr : 1.0125 ≤ r) (hrt : r < t) (ht : t ≤ 1.01325)
    (hb : t^2 ≤ d^2*(t^2-r^2)) :
    Allowed r t r d ∧ Allowed r r t d ∧ Allowed r t t (0.613*d) := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := hr0.trans hrt
  have hz : ratio ≤ r/t := by
    unfold ratio
    exact div_le_div₀ hr0.le hr ht0 ht
  have hz1 := (div_lt_one ht0).mpr hrt
  have hd : 1 ≤ d^2*(1-(r/t)^2) := by
    rw [div_pow]
    field_simp
    linarith
  exact ⟨fun w => by rw [div_self hr0.ne']; exact left_total w hz hz1 hd,
    fun w => by rw [div_self hr0.ne']; exact right_total w hz hz1 hd,
    fun w => both_total w hz hz1 hd⟩

theorem RunEstimates.products (h : RunEstimates e F H) (hc : 1.01325*(F+H) ≤ B) :
    Newton.SplitBounds e B := by
  constructor
  · intro r t d u v a b hr hrt ht hd hb hu hv bu bv
    have h1 : r ∈ Set.Icc (1.0125:ℝ) 1.01325 := ⟨hr,hrt.le.trans ht⟩
    have h2 : t ∈ Set.Icc (1.0125:ℝ) 1.01325 := ⟨hr.trans hrt.le,ht⟩
    obtain ⟨hl,hg,_⟩ := allowed hr hrt ht hb
    refine ⟨bil_bound h hc h1 h2 h1 hd hu hv bu bv hl hg, ?_⟩
    apply (bil_bound h hc h1 h1 h2 hd hv hu bv bu hg hl).enlarge
    exact le_of_eq (by ring)
  · intro r t d u a hr hrt ht hd hb hu bu
    have h1 : r ∈ Set.Icc (1.0125:ℝ) 1.01325 := ⟨hr,hrt.le.trans ht⟩
    have h2 : t ∈ Set.Icc (1.0125:ℝ) 1.01325 := ⟨hr.trans hrt.le,ht⟩
    obtain ⟨_,_,hw⟩ := allowed hr hrt ht hb
    apply (bil_bound h hc h1 h2 h2 (by positivity) hu hu bu bu hw hw).enlarge
    exact le_of_eq (by ring)

end
end Theory.KitaevCut.Renewal.Separator
