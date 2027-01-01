import BandUniform
import ClusterReturn

/-!
# An interval of consecutive failures of linear length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

open Cluster

theorem fill (hn : 0 < n) (hx : 0 < x) (hxy : x < y) (hk : 0 < k)
    (h : ∀ t ∈ Icc x y, Ready n k l t)
    (hi : Inside k i (density n x) (density n y)) :
    i ≤ 2*k ∧ Loss n k l i ∧ ∃ t ∈ Icc x y, Heavy n k i t := by
  have hp : (0:ℝ) < ((2*k:ℕ):ℝ) := by positivity
  have hd : ContinuousOn (density n) (Icc x y) :=
    fun t ht => (density_cont hn (hx.trans_le ht.1)).continuousWithinAt
  have hw : (i:ℝ)/((2*k:ℕ):ℝ) ∈ Icc (density n x) (density n y) :=
    ⟨(le_div_iff₀ hp).mpr hi.1.le,(div_le_iff₀ hp).mpr hi.2.le⟩
  have hi' := (div_lt_one hp).mp (hw.2.trans_lt (density_lt (hx.trans hxy) n))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxy.le hd hw
  have hz : offset n t k i = 0 := by
    rw [offset,he,show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast;rfl,mul_div_cancel₀ _ hp.ne',sub_self]
  have hl := h t ht i (by rw [hz,abs_zero]; exact zero_lt_one)
  exact ⟨Nat.cast_le.mp hi'.le,hl.1,t,ht,hl.2⟩

def Full (n l : ℕ) (a b : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ ∀ᶠ k in atTop, ∀ i,
    Inside k i x y → Loss n k l i ∧ Inside k i a b

theorem full (hn : 0 < n) (hw : 0 < w) (ho : Often n m w r)
    (hf : ∀ᶠ k in atTop, ∀ t ∈ Icc w r, ∀ i ≤ 2*k, Heavy n k i t → Inside k i a b) :
    Full n (allowance m n) a b := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := ho
  obtain ⟨x,y,hx,hxy,hy,h⟩ := Band.uniform hn (hw.trans_le hp) hpq he
  have hx' := (hw.trans_le hp).trans hx
  refine ⟨density n x,density n y,density_pos hn hx',density_increases hn hx' hxy,
    density_lt (hx'.trans hxy) n,?_⟩
  filter_upwards [h,hf,eventually_gt_atTop 0] with k hk hk' hk0 i hi
  obtain ⟨hi',hL,t,ht,hH⟩ := fill hn hx' hxy hk0 hk hi
  exact ⟨hL,hk' t ⟨(hp.trans hx.le).trans ht.1,ht.2.trans (hy.le.trans hq)⟩ i hi' hH⟩

theorem fixed (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (m : ℕ) :
    ∀ᶠ n in atTop, Full n (allowance m n) a b := by
  have hr := (rootLimit_mem.1.trans_lt hs.1).trans hs.2.1
  obtain ⟨w,hw,hwr,h⟩ := Cluster.window hr hs.2.2.2.1 ha hb
  filter_upwards [intervals hs hwr m,h,eventually_gt_atTop 0] with n ho hf hn
  exact full hn hw ho hf

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ r : ℝ, bulk r = 0 ∧ 98/1049 < Zoom.rate r ∧ Zoom.rate r < 7973/50000 ∧
      ∀ a b : ℝ, a < Zoom.rate r → Zoom.rate r < b → ∀ m : ℕ,
      ∀ᶠ n in atTop, Full n (allowance m n) a b := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  have hr := hs.1.trans hs.2.1
  refine ⟨r,hs.2.2.2.1,
    Zoom.numeric_lower.trans_lt (Zoom.rate_mono rootLimit_mem.1 hr),?_,
    fun _ _ ha hb m => Band.fixed hs ha hb m⟩
  rcases hs.2.2.1.eq_or_lt with he|he
  · rw [he]; exact Zoom.numeric_upper hp
  exact (Zoom.rate_mono (rootLimit_mem.1.trans hr.le) he).trans (Zoom.numeric_upper hp)

end
end Theory.KitaevCut.Band
