import CutBarrierWindow

/-!
# A pair of barriers implies a unique positive root
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

def EndSigns (k d : ℝ) (w z : Cube n → ℝ) : Prop :=
  ∀ i, i ≠ vac n → sqAt k (w-z) i < 0 ∧
    d^2 * (n+1:ℝ) * (w+z) i < sqAt k (w+z) i

structure Test (c d : ℝ) (w y z : Cube n → ℝ) : Prop where
  window : Window c d w y
  anchor : 0 < w (vac n)
  fixed : z (vac n) = 0
  bounds : ∀ i, 0 ≤ (w-z) i ∧ 0 ≤ (w+z) i
  low : EndSigns (c-d) d w z
  high : EndSigns (c+d) d w z
  room : ∀ x : Cube n → ℝ, (∀ i, |x i| ≤ z i) → ∀ i,
    |(direction n *ᵥ x) i| < slope 0 w y i ∧ |(direction n *ᵥ x) i| < slope 1 w y i

theorem Test.band (h : Test c d w y z) (ht : 0 < t) (hr : (D t n).det = 0)
    (hu : Good (D t n) u 0) : ∃ r : ℝ, 0 < r ∧ ∀ i, |(r • u - w) i| ≤ z i := by
  have loc := h.window.contains ht hr
  have st := site ht n
  have eq : (D t n * D t n) *ᵥ u = 0 := by
    rw [← mulVec_mulVec,kernel hu,mulVec_zero]
  apply squeeze st.neg (hu.pos st.neg st.conn) eq _ h.anchor h.fixed
  · exact fun i hi => below h.window.radius loc (h.bounds i).1
      (h.low i hi).1 (h.high i hi).1
  · exact fun i hi => above h.window.radius loc (h.bounds i).2
      (h.low i hi).2 (h.high i hi).2

theorem Test.cross (h : Test c d w y z) (ht : 0 < t) (hr : (D t n).det = 0)
    (hu : Good (D t n) u 0) (hs : 0 < s) (hr' : (D s n).det = 0)
    (hv : Good (D s n) v 0) : 0 < u ⬝ᵥ (direction n *ᵥ v) := by
  obtain ⟨r,hp,he⟩ := h.band hs hr' hv
  have space (i : Cube n) :=
    slope_lt (w := w) (y := y) (b := 1) (t := t) (i := i)
      ⟨ht.le,(root_bounds ht hr).2⟩
      ((h.room _ he i).1.trans_eq (one_mul _).symm)
      ((h.room _ he i).2.trans_eq (one_mul _).symm)
  have positive (i : Cube n) : 0 < slope t (r • v) y i := by
    have a := (abs_lt.mp (space i)).1
    rw [mulVec_sub,Pi.sub_apply,one_mul] at a
    simp only [slope,Pi.add_apply] at a ⊢
    linarith
  have pe := hu.pos (site ht n).neg (site ht n).conn
  have hq : 0 < u ⬝ᵥ slope t (r • v) y :=
    Finset.sum_pos (fun i _ => mul_pos (pe i) (positive i)) univ_nonempty
  rw [slope_dot ht hu,mulVec_smul,dotProduct_smul,smul_eq_mul] at hq
  exact pos_of_mul_pos_right hq hp.le

theorem Test.unique (h : Test c d w y z) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := by
  obtain ⟨hs,hrs⟩ := (firstRoot_least n).1
  obtain ⟨v,hv⟩ := root_witness hs hrs
  refine ⟨firstRoot n,⟨hs,hrs⟩,?_⟩
  rintro t ⟨ht,hrt⟩
  obtain ⟨u,hu⟩ := root_witness ht hrt
  exact same_root ht hu hv (h.cross ht hrt hu hs hrs hv)

theorem single_of_tests {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hc : ∀ N : ℕ, ∃ n ≥ N, ∃ c d : ℝ, ∃ w y z : Cube n → ℝ, Test c d w y z) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_at_most_two hp
  intro N
  obtain ⟨n,hn,_,_,_,_,_,h⟩ := hc N
  refine ⟨n,hn,?_⟩
  intro a b _ ha hab _ ra rb _
  exact hab.ne (h.unique.unique ⟨ha,ra⟩ ⟨ha.trans hab,rb⟩)

end
end Theory.KitaevCut.Barrier
