import LinearCountTotal

/-!
# A positive fraction of coefficients must fail near a common mark fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearCount
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

variable {x y w d g M : ℝ} {l : ℕ}

open scoped Classical
open Cluster

theorem common (hn : 0 < n) (hw : 0 < w) (ho : Often n m w r)
    (hf : ∀ᶠ k in atTop, ∀ t ∈ Icc w r, ∀ i ≤ 2*k, Heavy n k i t → Inside k i a b) :
    ∃ B : ℕ, ∀ᶠ k in atTop, k ≤ B * (restricted n k m a b).card := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := ho
  obtain ⟨x,y,M,hx,hxy,hy,hM,h⟩ := LinearCount.uniform hn (hw.trans_le hp) hpq he
  have hwx := hp.trans hx.le
  obtain ⟨B,hB⟩ := proportional hn (hw.trans_le hwx) hxy hM
  refine ⟨B,?_⟩
  filter_upwards [h,hf,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*M))] with k hk hk' hk0 hkM
  refine hB k _ hk0 (fun t ht => (hk t ht).2) (fun t ht => ?_)
  exact mass hk0 ((hw.trans_le hwx).trans_le ht.1) hM hkM
    (hk' t ⟨hwx.trans ht.1,ht.2.trans (hy.le.trans hq)⟩) (hk t ht)

theorem fixed (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop,
      k ≤ B * (restricted n k m a b).card := by
  have hr := (rootLimit_mem.1.trans_lt hs.1).trans hs.2.1
  obtain ⟨w,hw,hwr,h⟩ := Cluster.window hr hs.2.2.2.1 ha hb
  filter_upwards [intervals hs hwr m,h,eventually_gt_atTop 0] with n ho hf hn
  exact LinearCount.common hn hw ho hf

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ r : ℝ, bulk r = 0 ∧ 98/1049 < Zoom.rate r ∧ Zoom.rate r < 7973/50000 ∧
      ∀ a b : ℝ, a < Zoom.rate r → Zoom.rate r < b → ∀ m : ℕ,
      ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop,
        k ≤ B * (restricted n k m a b).card := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  have hr := hs.1.trans hs.2.1
  refine ⟨r,hs.2.2.2.1,
    Zoom.numeric_lower.trans_lt (Zoom.rate_mono rootLimit_mem.1 hr),?_,
    fun _ _ ha hb m => LinearCount.fixed hs ha hb m⟩
  rcases hs.2.2.1.eq_or_lt with he|he
  · rw [he]; exact Zoom.numeric_upper hp
  exact (Zoom.rate_mono (rootLimit_mem.1.trans hr.le) he).trans (Zoom.numeric_upper hp)

end
end Theory.KitaevCut.LinearCount
