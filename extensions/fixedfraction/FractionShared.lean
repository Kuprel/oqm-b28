import FractionForce

/-!
# Local coefficients at a fixed mark fraction across cuts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Cluster
variable {x y w d g f : ℝ} {l : ℕ}

/-- The mark fraction and allowance are fixed before the cut or walk length. -/
def Fails (n l : ℕ) (a b f : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ i : ℕ, |2*(k:ℝ)*f-i| < 1 → Loss n k l i ∧ Inside k i a b

theorem at_fraction (hn : 0 < n) (ht : 0 < t) (he : ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t)
    (hh : ∀ᶠ k in atTop, ∀ i ≤ 2*k, Heavy n k i t → Inside k i a b) :
    Fails n l a b (density n t) := by
  filter_upwards [all_close hn ht he,hh] with k hk hg i hi
  have hl := hk i hi
  have h : i ≤ 2*k := by
    have hu := mul_le_mul_of_nonneg_left (density_lt ht n).le
      (show 0 ≤ 2*(k:ℝ) by positivity)
    have h' : (i:ℝ) < ((2*k+1:ℕ):ℝ) := by
      push_cast
      linarith only [hu,(abs_lt.mp hi).1]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h')
  exact ⟨hl.1,hg _ h hl.2⟩

theorem shared (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (l : ℕ) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ᶠ n in atTop, ∀ f ∈ Ioo u v, Fails n l a b f := by
  have hy := rootLimit_mem.1.trans_lt hs.1
  have hr := hy.trans hs.2.1
  have hr₁ : r ≤ 1 := hs.2.2.1.trans ((lastLimit_lt 0).le.trans
    (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2)
  have hz := hs.2.2.2.1
  obtain ⟨w,hw,hw',hww⟩ := Cluster.window hr hz ha hb
  have hx : max y w < r := max_lt hs.2.1 hw'
  obtain ⟨p,q,hp,hpq,hq,he⟩ := force (hy.trans_le (le_max_left _ _)) hx hr₁
    (hs.2.2.2.2 _ ⟨le_max_left _ _,hx⟩) hz (by positivity : 0 ≤ (l:ℝ)+1)
  have hwp := (le_max_right _ _).trans_lt hp
  have hp₀ := hw.trans hwp
  obtain ⟨u,v,hu,huv,hv,h⟩ := spread hp₀ hpq (hq.trans_le hr₁)
  refine ⟨u,v,hu,huv,hv,?_⟩
  filter_upwards [hww,he,h,eventually_gt_atTop 0] with n hwk he' hn hn₀ f hf
  have hc : ContinuousOn (density n) (Icc p q) :=
    fun t ht => (density_cont hn₀ (hp₀.trans_le ht.1)).continuousWithinAt
  obtain ⟨t,ht,rfl⟩ :=
    intermediate_value_Icc hpq.le hc (show f ∈ Icc (density n p) (density n q) from
      ⟨(hn.1.trans hf.1).le,(hf.2.trans hn.2).le⟩)
  refine at_fraction hn₀ (hp₀.trans_le ht.1) (he' t ht) ?_
  filter_upwards [hwk] with k hk using hk t ⟨hwp.le.trans ht.1,ht.2.trans hq.le⟩

end
end Theory.KitaevCut.Fraction
