import ClusterWindow

/-!
# Many different failures in any neighborhood of a common mark fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cluster
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ}

open scoped Classical

def restricted (n k m : ℕ) (a b : ℝ) :=
  (bad n k m).filter (fun i => Inside k i a b)

theorem common (hn : 0 < n) (hw : 0 < w) (ho : Often n m w r)
    (hf : ∀ᶠ k in atTop, ∀ t ∈ Icc w r, ∀ i ≤ 2*k, Heavy n k i t → Inside k i a b) :
    ∃ B : ℕ, ∀ᶠ k in atTop, k ≤ B * Crowding.charge k (restricted n k m a b).card := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := ho
  obtain ⟨x,y,hx,hxy,hy,h⟩ := uniform hn (hw.trans_le hp) hpq he
  have hwx := hp.trans hx.le
  obtain ⟨c,_,hcount⟩ := abundant hn (hw.trans_le hwx) hxy
  obtain ⟨B,hB⟩ := exists_nat_ge c
  refine ⟨B,?_⟩
  filter_upwards [h,hf,eventually_ge_atTop 3] with k hk hk' hk3
  apply transfer hk3 hB
  refine hcount k _ _ hk3 (fun i hi =>
    Nat.le_of_lt_succ (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1))
    hk ?_
  intro t ht
  obtain ⟨i,hi,hl,hw'⟩ := heavy ((hw.trans_le hwx).trans_le ht.1) (hk t ht)
  have hv := hk' t ⟨hwx.trans ht.1,ht.2.trans (hy.le.trans hq)⟩ i hi hw'
  exact ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hl⟩,hv⟩,hw'⟩

theorem fixed (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop,
      k ≤ B * Crowding.charge k (restricted n k m a b).card := by
  have hr := (rootLimit_mem.1.trans_lt hs.1).trans hs.2.1
  obtain ⟨w,hw,hwr,h⟩ := window hr hs.2.2.2.1 ha hb
  filter_upwards [intervals hs hwr m,h,eventually_gt_atTop 0] with n ho hf hn
  exact common hn hw ho hf

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ r : ℝ, bulk r = 0 ∧ 98/1049 < Zoom.rate r ∧ Zoom.rate r < 7973/50000 ∧
      ∀ a b : ℝ, a < Zoom.rate r → Zoom.rate r < b → ∀ m : ℕ,
      ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop,
        k ≤ B * Crowding.charge k (restricted n k m a b).card := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  have hr := hs.1.trans hs.2.1
  refine ⟨r,hs.2.2.2.1,
    Zoom.numeric_lower.trans_lt (Zoom.rate_mono rootLimit_mem.1 hr),?_,
    fun _ _ ha hb m => fixed hs ha hb m⟩
  rcases hs.2.2.1.eq_or_lt with he|he
  · rw [he]; exact Zoom.numeric_upper hp
  exact (Zoom.rate_mono (rootLimit_mem.1.trans hr.le) he).trans (Zoom.numeric_upper hp)

end
end Theory.KitaevCut.Cluster
