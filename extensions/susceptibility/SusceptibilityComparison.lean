import SusceptibilityExpansion

/-!
# A sign question for two finite linear solves

A return to zero energy would force an eventual increase in the
right slope of the first bond between two arbitrarily close couplings.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def susceptibility (t : ℝ) (n : ℕ) :=
  4 * (source t n ⬝ᵥ ((mass t n)⁻¹ *ᵥ source t n))

theorem susceptibility_eq (t : ℝ) (n : ℕ) :
    susceptibility t n = 1 - loss t n := by
  rw [susceptibility,loss,response,mulVec_smul,dotProduct_smul,smul_eq_mul]
  ring

theorem susceptibility_slope (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => bond t r (n+1) / r) (𝓝[>] (0:ℝ)) (𝓝 (susceptibility t n)) := by
  rw [susceptibility_eq];exact bond_slope ht n

theorem reversal
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hd : 0 < d) :
    ∃ a b x : ℝ, rootLimit < a ∧ a < b ∧ b ≤ lastLimit ∧ b-a < d ∧ 0 < x ∧
      ∀ᶠ n : ℕ in atTop, susceptibility a n + x < susceptibility b n := by
  obtain ⟨t,ht,hu⟩ := positive_interior hp fail
  obtain ⟨a,b,ha,hab,hb,hg,he,hz⟩ := near_zero ht.1 ht.2 hu hd
  have ha' := rootLimit_mem.1.trans_lt (ht.1.trans_le ha)
  have hb' := ha'.trans hab
  have hpa : 0 < bulk a := (nonnegative ha').lt_of_ne
    (fun h => he.ne' ((limit_zero_iff ha').mpr h.symm))
  obtain ⟨x,hx,hh⟩ := loss_gap ha' hpa
  refine ⟨a,b,x/2,ht.1.trans_le ha,hab,hb,hg,half_pos hx,?_⟩
  filter_upwards [hh,loss_small hb' ((limit_zero_iff hb').mp hz)
    (half_pos hx)] with n hn hn'
  rw [susceptibility_eq,susceptibility_eq]
  linarith only [hn,hn']

theorem single_iff_no_reversal
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ a b : ℝ, 0 < a → a < b → b-a < d → ∀ x : ℝ, 0 < x →
        ∀ N : ℕ, ∃ n ≥ N, firstRoot n < a → b < lastRoot n →
          susceptibility b n ≤ susceptibility a n + x := by
  constructor
  · intro h a b ha hab _ x hx N
    rcases le_or_gt a lastLimit with hl|hl
    · have hz := (limit_zero_iff ha).mp (limit_interior hp h ha hl)
      obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and (loss_small ha hz hx)).exists
      refine ⟨n,hn,fun _ _ => ?_⟩
      rw [susceptibility_eq,susceptibility_eq]
      linarith only [hn',(loss_range (ha.trans hab) n).1]
    · obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
        (lastRoot_tendsto.eventually (Iio_mem_nhds (hl.trans hab)))).exists
      exact ⟨n,hn,fun _ h' => False.elim (h'.not_ge (le_of_lt hn'))⟩
  · intro h
    by_contra fail
    obtain ⟨a,b,x,ha,hab,hb,hg,hx,he⟩ := reversal hp fail hd
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and
      (firstRoot_tendsto.eventually (Iio_mem_nhds ha)))
    obtain ⟨n,hn,h'⟩ := h a b (rootLimit_mem.1.trans_lt ha) hab hg x hx N
    exact (hN n hn).1.not_ge (h' (hN n hn).2 (hb.trans_lt (lastLimit_lt n)))

theorem single_of_antitone
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ a b : ℝ, 0 < a → a < b →
      ∀ N : ℕ, ∃ n ≥ N, susceptibility b n ≤ susceptibility a n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff_no_reversal hp zero_lt_one).mpr
  intro a b ha hab _ x hx N
  obtain ⟨n,hn,hs⟩ := h a b ha hab N
  exact ⟨n,hn,fun _ _ => hs.trans (le_add_of_nonneg_right hx.le)⟩

end
end Theory.KitaevCut.Susceptibility
