import BandFailure

/-!
# An interval on which every nearest index fails uniformly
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

def Ready (n k l : ℕ) (t : ℝ) := ∀ i, |offset n t k i| < 1 → Loss n k l i ∧ Heavy n k i t

theorem closed_test (hn : 0 < n) (ha : 0 < a) (b : ℝ) (l k i : ℕ) :
    IsClosed {t | t ∈ Icc a b ∧ (|offset n t k i| < 1 → Loss n k l i ∧ Heavy n k i t)} := by
  have hc : ContinuousOn (fun t => |offset n t k i|) (Icc a b) := by
    intro t ht
    exact (((continuousAt_const.mul (density_cont hn (ha.trans_le ht.1))).sub
      continuousAt_const).abs).continuousWithinAt
  have h1 := isClosed_Icc.isClosed_le (continuousOn_const (c:=(1:ℝ))) hc
  have hg : ContinuousOn (fun t => growth n t ^ (2*k)) (Icc a b) :=
    fun t ht => ((growth_cont hn (ha.trans_le ht.1)).pow _).continuousWithinAt
  have hp : Continuous (fun t : ℝ => ((k:ℝ)*(2*k+1))*(((chosenEmpty n k).coeff i:ℝ)*t^i)) := by
    fun_prop
  have h2 := isClosed_Icc.isClosed_le hg hp.continuousOn
  by_cases he : Loss n k l i
  · convert h1.union h2 using 1
    ext
    simp only [Set.mem_ofPred_eq,Set.mem_union,he,true_and,Heavy,
      imp_iff_not_or,not_lt]
    tauto
  convert h1 using 1
  ext
  simp only [Set.mem_ofPred_eq,he,false_and,imp_false,not_lt]

theorem closed_ready (hn : 0 < n) (ha : 0 < a) (b : ℝ) (l k : ℕ) :
    IsClosed {t | t ∈ Icc a b ∧ Ready n k l t} := by
  convert isClosed_iInter (closed_test hn ha b l k) using 1
  ext t
  simp only [Set.mem_ofPred_eq,Set.mem_iInter,Ready]
  exact ⟨fun h i => ⟨h.1,h.2 i⟩,fun h => ⟨(h 0).1,fun i => (h i).2⟩⟩

theorem uniform (hn : 0 < n) (ha : 0 < a) (hb : a < b)
    (h : ∀ t ∈ Ioo a b, ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t) :
    ∃ x y, a < x ∧ x < y ∧ y < b ∧ ∀ᶠ k in atTop, ∀ t ∈ Icc x y, Ready n k l t := by
  let F := fun N : ℕ => ⋂ k, ⋂ (_ : N ≤ k), {t | t ∈ Icc a b ∧ Ready n k l t}
  have hF : ∀ N, IsClosed (F N) :=
    fun N => isClosed_iInter fun k => isClosed_iInter fun _ => closed_ready hn ha b l k
  have hh : Ioo a b ⊆ ⋃ N, F N := by
    intro t ht
    obtain ⟨N,hN⟩ := eventually_atTop.mp (all_close hn (ha.trans ht.1) (h t ht))
    exact Set.mem_iUnion.mpr ⟨N,Set.mem_iInter₂.mpr fun k hk =>
      ⟨⟨ht.1.le,ht.2.le⟩,hN k hk⟩⟩
  have hn' : ∃ N, (interior (F N)).Nonempty := by
    by_contra! h'
    have he := interior_iUnion_of_isClosed hF (fun N => by
      rw [IsNowhereDense,(hF N).closure_eq]; exact h' N)
    have hle := interior_mono hh
    rw [he,isOpen_Ioo.interior_eq] at hle
    obtain ⟨t,ht⟩ := exists_between hb
    exact hle ht
  obtain ⟨N,hN⟩ := hn'
  obtain ⟨p,q,hpq,hpq'⟩ := isOpen_interior.exists_Ioo_subset hN
  have hq : ∀ t ∈ Ioo p q, ∀ k, N ≤ k → t ∈ Icc a b ∧ Ready n k l t :=
    fun _ ht => Set.mem_iInter₂.mp (interior_subset (hpq' ht) : _ ∈ F N)
  obtain ⟨d,hd,hdq⟩ := exists_between hpq
  obtain ⟨e,he,heq⟩ := exists_between hdq
  obtain ⟨x,hx,hxe⟩ := exists_between he
  obtain ⟨y,hy,hye⟩ := exists_between hxe
  refine ⟨x,y,((hq d ⟨hd,hdq⟩ N le_rfl).1.1).trans_lt hx,hy,
    hye.trans_le (hq e ⟨hd.trans he,heq⟩ N le_rfl).1.2,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  exact fun t ht => (hq t ⟨(hd.trans hx).trans_le ht.1,ht.2.trans_lt (hye.trans heq)⟩ k hk).2

end
end Theory.KitaevCut.Band
