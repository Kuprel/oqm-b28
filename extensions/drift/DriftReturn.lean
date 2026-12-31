import DriftWindow

/-!
# A return forces unbounded excess in the expected number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real

variable {x d : ℝ} {u : Vec n}

theorem loss (hx : 0 < x) (ht : x ≤ t) (hd : 0 ≤ d)
    (hu : Good (D t n) u s) (hs : 2 ≤ s)
    (h : u ⬝ᵥ (direction n *ᵥ u) < -((16*d/x)/4)*s) :
    u ⬝ᵥ (direction n *ᵥ u) - 1 + 2*d*odds u < 0 := by
  have ht₀ := hx.trans_le ht
  have hq : odds u ≤ 2*s/x := by
    apply (le_div_iff₀ hx).mpr
    have hn := mul_le_mul_of_nonneg_right ht
      (show 0 ≤ odds u from div_nonneg (singles_nonnegative hu.nonneg) (hu.nonneg _))
    linarith only [hn,hs,ht₀,mode_identity ht₀ hu]
  have h' : -((16*d/x)/4)*s = -(2*d)*(2*s/x) := by ring
  rw [h'] at h
  linarith only [h,mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*d by positivity)]

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ x : ℝ, rootLimit < x ∧ ∀ d : ℝ, 0 ≤ d →
      ∃ b c : ℝ, x < b ∧ b < c ∧ c < lastLimit ∧
        ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
          ∀ t ∈ Icc b c, ∀ᶠ k in atTop, signal n k d t < 0 := by
  obtain ⟨x,hx,hx'⟩ := Descent.positive_interior hp fail
  have hx₀ := rootLimit_mem.1.trans_lt hx.1
  have hone : lastLimit < 1 :=
    (lastLimit_lt 0).trans_le (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  refine ⟨x,hx.1,fun d hd => ?_⟩
  have hK : 0 ≤ 16*d/x := by positivity
  obtain ⟨b,c,r,hb,hbc,hc,hr,he⟩ := after_point hx hx' hK
  have hh : Tendsto (fun n : ℕ => √((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)
  refine ⟨b,c,hb,hbc,hc,?_⟩
  filter_upwards [he,hh.eventually (eventually_ge_atTop (8/r))] with n hn hw
  refine ⟨hn.1,hn.2.1,fun t ht => ?_⟩
  have htn := hb.le.trans ht.1
  have ht₀ := hx₀.trans_le htn
  have ht₁ := ht.2.trans (hc.trans hone).le
  have hw₁ : 8 ≤ r * √((n:ℝ)+1) := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp hw
  have hsite := site ht₀ n
  obtain ⟨u,s,hu⟩ := exists_good hsite.dsym hsite.neg hsite.conn
  have hm := hn.2.2 t ht u hu.unit (near_cost ht₀ ht₁ hu hw₁)
  obtain ⟨hs,hg⟩ := steep ht₀ hu hK hr hw₁ hm
  exact eventual_deficit ht₀ hu (loss hx₀ htn hd hu hs hg)

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ x : ℝ, rootLimit < x → ∃ d : ℝ, 0 ≤ d ∧
      ∀ t : ℚ, x < (t:ℝ) → (t:ℝ) < lastLimit →
        ∃ᶠ n in atTop, ∃ᶠ k in atTop, 0 ≤ signal n k d t) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨x,hx,hbad⟩ := necessary hp h
  obtain ⟨d,hd,hgood⟩ := test x hx
  obtain ⟨b,c,hb,hbc,hc,he⟩ := hbad d hd
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hbc
  obtain ⟨n,hn,_,_,hf⟩ := ((hgood t (hb.trans ht) (ht'.trans hc)).and_eventually he).exists
  obtain ⟨k,hk,hk'⟩ := (hn.and_eventually (hf t ⟨ht.le,ht'.le⟩)).exists
  exact hk'.not_ge hk

end
end Theory.KitaevCut.Drift
