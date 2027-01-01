import LowMirrorMinimum
import Interval98Bracket

/-!
# A quantitative obstruction restricted to the left half and the limiting interval
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

structure Selected (t : ℝ) (i : ℕ) (u : Cube n → ℝ) : Prop where
  inside : t ∈ Ioo (firstRoot n) (lastRoot n)
  bounds : t ∈ Ioo (49/500 : ℝ) (798/4601)
  good : Good (D t n) u 0
  start : 0 < i
  left : 2*i ≤ n
  least : ∀ j ≤ n, localSlope u i ≤ localSlope u j
  loss : localSlope u 0 + ((n:ℝ)-1)*(u ⬝ᵥ (raise n i *ᵥ u)) ≤ 0

theorem pos (h : Selected t i u) : 0 < t := (firstRoot_least n).1.1.trans h.inside.1

theorem lt (h : Selected t i u) : i < n := by
  have := h.left
  have := h.start
  omega

theorem negative (h : Selected t i u) : localSlope u i < 0 := by
  have hp : 0 < localSlope u 0 := OneField.first_pos (pos h) h.good
  have hl := h.loss
  have hi := lt h
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold localSlope
  rw [TiltField.half hi]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (neg_of_mul_neg_right (show ((n:ℝ)-1)*(u ⬝ᵥ (raise n i *ᵥ u)) < 0 by
      linarith only [hl,hp]) (sub_nonneg.mpr hn))

theorem select (hx : t ∈ Ioo (firstRoot n) (lastRoot n))
    (ht : t ∈ Ioo (49/500 : ℝ) (798/4601)) (hu : Good (D t n) u 0)
    (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) : ∃ i, Selected t i u := by
  have h0 := (firstRoot_least n).1.1.trans hx.1
  obtain ⟨i,hi,hj,_,hm⟩ := left_min h0 hu hw
  have hl : i < n := by omega
  refine ⟨i,hx,ht,hu,hi,hj,hm,?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have h := size_bound h0 hu hw hm
    unfold localSlope at h ⊢
    rw [TiltField.half hl] at h
    push_cast
    linarith only [h]

theorem interval : ∀ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    t ∈ Ioo (49/500 : ℝ) (798/4601) := by
  have h := Count.Interval98.bracket.2.2.1
  filter_upwards [lastRoot_tendsto.eventually (gt_mem_nhds h)] with n hn
  intro t ht
  exact ⟨Count.Interval98.limit_lower.trans_lt ((rootLimit_lt n).trans ht.1),ht.2.trans hn⟩

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, ∃ (t : ℝ) (i : ℕ) (u : Cube n → ℝ), Selected t i u := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k,interval] with n hn hI
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  obtain ⟨i,hi⟩ := select (h.inside j) (hI _ (h.inside j)) hu hl
  exact ⟨_,i,u,hi⟩

end
end Theory.KitaevCut.LowMirror
