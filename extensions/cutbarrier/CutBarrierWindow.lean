import CutBarrierBand

/-!
# Enclosing every positive root with two vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

open Filter
open scoped Topology

def slope (t : ℝ) (w y : Cube n → ℝ) := direction n *ᵥ w + D t n *ᵥ y

theorem slope_eq (w y : Cube n → ℝ) (t : ℝ) (i : Cube n) :
    slope t w y i = (1-t) * slope 0 w y i + t * slope 1 w y i := by
  unfold slope
  rw [affine t 0,affine 1 0]
  simp only [Pi.add_apply,add_mulVec,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  ring

theorem slope_dot (ht : 0 < t) (hu : Good (D t n) u 0) (w y : Cube n → ℝ) :
    u ⬝ᵥ slope t w y = u ⬝ᵥ (direction n *ᵥ w) := by
  rw [slope,dotProduct_add,symm_dot (site ht n).dsym u,kernel hu,zero_dotProduct,add_zero]

theorem slope_lt (ht : t ∈ Icc (0:ℝ) 1) {i : Cube n}
    (hl : a < b * slope 0 w y i) (hr : a < b * slope 1 w y i) :
    a < b * slope t w y i := by
  rw [slope_eq]
  by_cases h0 : t = 0
  · simpa [h0] using hl
  have hf := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr ht.2)
  have hg := mul_lt_mul_of_pos_left hr (ht.1.lt_of_ne (Ne.symm h0))
  linarith

structure Window (c d : ℝ) (w y : Cube n → ℝ) : Prop where
  radius : 0 < d
  left : ∀ i, |(D c n *ᵥ w) i| < d * slope 0 w y i
  right : ∀ i, |(D c n *ᵥ w) i| < d * slope 1 w y i

theorem Window.contains (h : Window c d w y) (ht : 0 < t) (hr : (D t n).det = 0) :
    |t-c| < d := by
  obtain ⟨u,hu⟩ := root_witness ht hr
  have hu' := hu.pos (site ht n).neg (site ht n).conn
  have err (i : Cube n) : |(D c n *ᵥ w) i| < d * slope t w y i :=
    slope_lt ⟨ht.le,(root_bounds ht hr).2⟩ (h.left i) (h.right i)
  have ep : 0 < u ⬝ᵥ slope t w y :=
    Finset.sum_pos (fun i _ => mul_pos (hu' i)
      (pos_of_mul_pos_right ((abs_nonneg _).trans_lt (err i)) h.radius.le)) univ_nonempty
  have hj : |u ⬝ᵥ (D c n *ᵥ w)| < d * (u ⬝ᵥ slope t w y) := by
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    rw [mul_sum]
    refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
    rw [abs_mul,abs_of_pos (hu' i)]
    linarith [mul_lt_mul_of_pos_left (err i) (hu' i)]
  have he : u ⬝ᵥ (D c n *ᵥ w) = -((t-c) * (u ⬝ᵥ slope t w y)) := by
    rw [slope_dot ht hu]
    linarith [pairing ht hu c w]
  rw [he,abs_neg,abs_mul,abs_of_pos ep] at hj
  exact lt_of_mul_lt_mul_right hj ep.le

theorem Window.width (h : Window c d w y) : lastRoot n - firstRoot n < 2*d := by
  have f := (abs_lt.mp (h.contains (firstRoot_least n).1.1 (firstRoot_least n).1.2)).1
  have l := (abs_lt.mp (h.contains (lastRoot_greatest n).1.1 (lastRoot_greatest n).1.2)).2
  linarith

theorem single_of_windows {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ c d : ℝ, d ≤ δ ∧
      ∃ w y : Cube n → ℝ, Window c d w y) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  rw [single_iff_limits hp]
  by_contra hn
  have lt := rootLimit_le_lastLimit.lt_of_ne hn
  have lim := lastRoot_tendsto.sub firstRoot_tendsto
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (lim.eventually (lt_mem_nhds (show (lastLimit-rootLimit)/2 < lastLimit-rootLimit by linarith)))
  obtain ⟨m,hm,_,_,hd,_,_,h⟩ := hc ((lastLimit-rootLimit)/4) (by linarith) N
  have h' : (lastLimit-rootLimit)/2 < lastRoot m - firstRoot m := hN m hm
  linarith [h.width]

end
end Theory.KitaevCut.Barrier
