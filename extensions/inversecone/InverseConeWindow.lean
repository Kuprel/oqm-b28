import InverseConeDefect

/-!
# Choosing an interval immediately after a zero
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def FirstZero (p : ℝ) : Prop :=
  IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p

def SingleZeroSet (p : ℝ) : Prop :=
  ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0

/-- A nontrivial closed interval carrying a uniform positive density
bound. Its upper endpoint is close enough to the preceding zero. -/
structure Window (p α a b d K : ℝ) : Prop where
  left : p ≤ α
  pos : 0 < α
  zero : densityE α = 0
  first : α < a
  width : a < b
  last : b < 1/2
  margin : 0 < d
  low : ∀ β ∈ Icc a b, d ≤ densityE β
  short : (b-α)*K ≤ α/2

theorem left_edge (hp : FirstZero p) (hf : ¬SingleZeroSet p) :
    ∃ α t : ℝ, p ≤ α ∧ densityE α = 0 ∧ α < t ∧ t < 1/2 ∧
      ∀ β ∈ Ioc α t, 0 < densityE β := by
  unfold SingleZeroSet at hf
  push Not at hf
  obtain ⟨t,ht,hn⟩ := hf
  have et : t < 1/2 := ht.2.lt_of_ne (fun e => hn (e.symm ▸ density_half))
  let Z := Icc 0 (1/2 : ℝ) ∩ densityE ⁻¹' {0}
  have hc : IsClosed Z :=
    density_continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset hc inter_subset_left
  obtain ⟨α,hα⟩ := (hk.inter_right (isClosed_Iic (a := t))).exists_isGreatest
    ⟨p,hp.1,ht.1⟩
  have hz : densityE α = 0 := hα.1.1.2
  have hal : α ≤ t := hα.1.2
  refine ⟨α,t,hp.2 hα.1.1,hz,hal.lt_of_ne (fun e => hn (e ▸ hz)),et,?_⟩
  intro β hβ
  have hb : β ∈ Icc 0 (1/2 : ℝ) :=
    ⟨hα.1.1.1.1.trans hβ.1.le,hβ.2.trans et.le⟩
  refine lt_of_le_of_ne (density_nonneg hb) fun e => ?_
  exact hβ.1.not_ge (hα.2 ⟨⟨hb,e.symm⟩,hβ.2⟩)

theorem window_exists (hp : FirstZero p) (h0 : 0 < p)
    (hf : ¬SingleZeroSet p) (hK : 0 ≤ K) :
    ∃ α a b d : ℝ, Window p α a b d K := by
  obtain ⟨α,t,hpα,hz,hat,ht,he⟩ := left_edge hp hf
  have ha := h0.trans_le hpα
  have e : 0 < 2*(K+1) := by positivity
  let b := min t (α+α/(2*(K+1)))
  have hb : α < b := lt_min hat (lt_add_of_pos_right _ (div_pos ha e))
  have hbt : b ≤ t := min_le_left _ _
  obtain ⟨a,hα,hab⟩ := exists_between hb
  have sub : Icc a b ⊆ Ioc α t := fun _ h => ⟨hα.trans_le h.1,h.2.trans hbt⟩
  have sub' : Icc a b ⊆ Icc 0 (1/2 : ℝ) :=
    fun _ h => ⟨(ha.trans (sub h).1).le,(sub h).2.trans ht.le⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab.le) (density_continuous.mono sub')
  refine ⟨α,a,b,densityE x,hpα,ha,hz,hα,hab,hbt.trans_lt ht,he x (sub hx),
    fun _ h => hmin h,?_⟩
  have z : b ≤ α+α/(2*(K+1)) := min_le_right _ _
  have q := (le_div_iff₀ e).mp (show b-α ≤ α/(2*(K+1)) by linarith only [z])
  linarith only [q,hb]

end
end Theory.KitaevPauli.Ring.InverseCone
