import BoundaryTest

/-!
# A local characterization of zero bulk energy

At a zero the first-bond expectation approaches its maximum possible
value uniformly over the new coefficient. Positive energy forces
a persistent deficit on a finite grid of coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem total_mono (ht : 0 < t) : Monotone (total t) := by
  intro i j hij
  unfold total
  have hh : 0 ≤ signal t i := zero_le_one.trans (signal_ge ht i)
  exact pow_le_pow_left₀ (mul_nonneg ht.le hh)
    (mul_le_mul_of_nonneg_left ((signal_strict ht).monotone hij) ht.le) _

theorem total_bounded (ht : 0 < t) (hz : bulk t = 0) (n : ℕ) : total t n < 1/2 := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  rw [total_eq ht hu]
  exact Splice.strict ht hz hu

theorem sum_squares (ht : 0 < t) (hz : bulk t = 0) (r : ℕ → ℝ)
    (hr : ∀ i, r i ∈ Icc 0 t) (m : ℕ) :
    ∑ i ∈ Finset.range m, deficit t (r i) i ^ 2 < 1/2 - t^2 := by
  have h := Finset.sum_le_sum (s := Finset.range m) fun i _ =>
    deficit_sq ht (hr i).1 (hr i).2 i
  rw [Finset.sum_range_sub] at h
  have hh : t^2 ≤ total t 0 := by
    unfold total
    exact pow_le_pow_left₀ ht.le (le_mul_of_one_le_right ht.le (signal_ge ht 0)) _
  linarith only [total_bounded ht hz m,h,hh]

theorem saturated (ht : 0 < t) (hz : bulk t = 0) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc 0 t, deficit t r n < x := by
  have hb : BddAbove (Set.range (total t)) :=
    ⟨1/2,by rintro _ ⟨n,rfl⟩;exact (total_bounded ht hz n).le⟩
  have hh := tendsto_atTop_ciSup (total_mono ht) hb
  have he := hh.eventually (Ioi_mem_nhds
    (show (⨆ i, total t i)-x^2 < ⨆ i, total t i by
      exact sub_lt_self _ (by positivity)))
  filter_upwards [he] with n hn r hr
  have h' : (⨆ i, total t i)-x^2 < total t n := hn
  by_contra! bad
  linarith only [h',le_ciSup hb (n+1),deficit_sq ht hr.1 hr.2 n,
    pow_le_pow_left₀ hx.le bad 2]

theorem bond_limit (ht : 0 < t) (hz : bulk t = 0) (hr : r ∈ Icc 0 t) :
    Tendsto (bond t r) atTop (𝓝 r) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun y hy => ?_⟩
  · filter_upwards [saturated ht hz (sub_pos.mpr hx)] with n hn
    have := hn r hr
    unfold deficit at this
    linarith
  · exact Eventually.of_forall fun n => lt_of_le_of_lt
      (sub_nonneg.mp (deficit_bounds ht hr.1 n).1) hy

theorem point_range (ht : 0 < t) (hj : j < m) :
    point t m (j+1) ∈ Ioc 0 t := by
  have hm := Nat.zero_lt_of_lt hj
  refine ⟨by unfold point;positivity,?_⟩
  calc
    point t m (j+1) ≤ point t m m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
    _ = t := point_end hm t

open Finset in
theorem small_block (ht : 0 < t) (hm : 0 < m) (n : ℕ)
    (h : ∀ i < m, ∀ j < m, deficit t (point t m (j+1)) (n+i) ≤ x) :
    grid t t m n ≤ m*(2*t*x) := by
  have h' : ∀ i ∈ range m, row t t m (n+i) ≤ 2*t*x := by
    intro i hi
    have a := sum_le_card_nsmul (range m)
      (fun j => deficit t (point t m (j+1)) (n+i)) x
      (fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj))
    rw [card_range,nsmul_eq_mul] at a
    exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*(t/m))).trans_eq
      (by field_simp)
  simpa only [grid,card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range m) (fun i => row t t m (n+i)) (2*t*x) h'

theorem persistent_deficit (ht : 0 < t) (hz : bulk t ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ x : ℝ, 0 < x ∧
      ∀ n : ℕ, ∃ i < m, ∃ j < m, x < deficit t (point t m (j+1)) (n+i) := by
  have hl : 0 < limit t := lt_of_le_of_ne (sq_nonneg _)
    (Ne.symm (mt (limit_zero_iff ht).mp hz))
  obtain ⟨k,hk⟩ := exists_nat_gt ((error t+t^2)/(limit t/2))
  have hm : 0 < k+1 := Nat.succ_pos _
  have hi := (div_lt_iff₀ (by positivity : 0 < limit t/2)).mp hk
  let x := limit t/(4*t)
  have he : 2*t*x = limit t/2 := by unfold x;field_simp;norm_num
  refine ⟨k+1,hm,x,by unfold x;positivity,fun n => ?_⟩
  by_contra! h
  have a := small_block ht hm n h
  rw [he] at a
  have b := lower_grid ht hm n
  rw [Nat.cast_succ] at a b
  linarith only [hl,hi,a,b]


theorem zero_iff_bond (ht : 0 < t) :
    bulk t = 0 ↔ ∀ r ∈ Ioc 0 t, Tendsto (bond t r) atTop (𝓝 r) := by
  constructor
  · exact fun h _ hr => bond_limit ht h ⟨hr.1.le,hr.2⟩
  · intro h
    by_contra hz
    obtain ⟨m,_,x,hx,bad⟩ := persistent_deficit ht hz
    have hs : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range m,
        deficit t (point t m (j+1)) n ≤ x := by
      apply (eventually_all_finset _).mpr
      intro j hj
      let r := point t m (j+1)
      have hb := h r (point_range ht (Finset.mem_range.mp hj))
      filter_upwards [hb.eventually (Ioi_mem_nhds (sub_lt_self r hx))] with n hn
      have : r-x < bond t r n := hn
      show r - bond t r n ≤ x
      linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1 hs
    obtain ⟨i,_,j,hj,hbad⟩ := bad N
    exact hbad.not_ge (hN (N+i) (by omega) j (Finset.mem_range.mpr hj))

end
end Theory.KitaevCut.Boundary
