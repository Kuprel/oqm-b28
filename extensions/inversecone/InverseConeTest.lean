import InverseConeBlock

/-!
# A criterion based on sums of rational inverse charges
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

/-- Fix a block length. Infinitely many grid resolutions must pass.
Different blocks may use different unbounded sets of ring sizes. -/
def GridChecks (p K : ℝ) (k : ℕ) : Prop :=
  ∀ l : ℕ, ∃ m ≥ l, ∀ j : ℕ, segment p m j k →
    ∀ r : ℕ, ∃ n ≥ r, ∀ u : Vec n, InCone u →
      -K * nsq u ≤ blockForm m j k u

theorem grid_obstruction (hp : FirstZero p) (hf : ¬SingleZeroSet p)
    (hc : 0 < c) (hcp : c < p) (hk : 0 < k) :
    ∃ l : ℕ, ∀ m ≥ l, ∃ j : ℕ, segment p m j k ∧
      ∃ r : ℕ, ∀ n ≥ r, ∃ u : Vec n, InCone u ∧ 0 < nsq u ∧
        blockForm m j k u < -c * harmonicSum k * nsq u := by
  obtain ⟨α,t,hpα,hz,hat,ht,he⟩ := left_edge hp hf
  have ha := (hc.trans hcp).trans_le hpα
  obtain ⟨l,hl⟩ := grid_end hat ha hk
  refine ⟨l,fun m hm => ?_⟩
  obtain ⟨hm',he'⟩ := hl m hm
  let j := ⌊(m:ℝ)*α⌋₊
  have hfirst : α < point m j 0 := grid_start hm' α
  have hr : point m j 0 < t := (point_mono hm' j (Nat.zero_le (k-1))).trans_lt he'
  refine ⟨j,⟨hpα.trans_lt hfirst,he'.trans ht⟩,?_⟩
  obtain ⟨d,hd,hd'⟩ := density_floor (ha.trans hfirst) ht hr.le
    (fun β h => he β ⟨hfirst.trans_le h.1,h.2⟩)
  have hw : Window p α (point m j 0) t d 0 :=
    ⟨hpα,ha,hz,hfirst,hr,ht,hd,hd',by rw [mul_zero]; exact half_pos ha |>.le⟩
  exact block_violation hw hc hcp hm' hk he'.le rfl

theorem single_of_grid (hp : FirstZero p)
    (hc : 0 < c) (hcp : c < p) (hk : 0 < k)
    (hK : K ≤ c * harmonicSum k) (h : GridChecks p K k) :
    SingleZeroSet p := by
  by_contra hf
  obtain ⟨l,hl⟩ := grid_obstruction hp hf hc hcp hk
  obtain ⟨m,hm,g⟩ := h l
  obtain ⟨j,hj,r,hr⟩ := hl m hm
  obtain ⟨n,hn,hc'⟩ := g j hj r
  obtain ⟨u,hu,hv,e⟩ := hr n hn
  have w := mul_le_mul_of_nonneg_right hK hv.le
  linarith only [w,e,hc' u hu]

/-- A uniform allowance of any finite size suffices when the tester
can take every fixed positive block length. -/
theorem single_of_arbitrary_allowance (hp : FirstZero p) (h0 : 0 < p)
    (h : ∀ k : ℕ, 0 < k → GridChecks p K k) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  have hc : 0 < p/2 := by positivity
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (grows.eventually (eventually_ge_atTop (K/(p/2))))).exists
  have hK : K ≤ p/2 * harmonicSum k := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp he
  exact single_of_grid hp hc (by linarith) hk hK (h k hk)

end
end Theory.KitaevPauli.Ring.InverseCone
