import CutDirection

/-!
# The largest finite root below a return to zero density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

/-- A positive root with a whole interval of negative signed ground values on its right. -/
structure Falling (b : ℝ) (n : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  lt : t < b
  singular : (D t n).det = 0
  right : ∀ r ∈ Ioc t b, NegativeAt r n

/-- We use this supremum only after proving the set nonempty. -/
def below (b : ℝ) (n : ℕ) : ℝ :=
  sSup ({t : ℝ | 0 < t ∧ (D t n).det = 0} ∩ Iic b)

theorem Falling.greatest (h : Falling b n t) :
    IsGreatest ({r : ℝ | 0 < r ∧ (D r n).det = 0} ∩ Iic b) t := by
  refine ⟨⟨⟨h.pos,h.singular⟩,h.lt.le⟩,?_⟩
  rintro r ⟨⟨_,hr⟩,hb⟩
  exact le_of_not_gt fun ht => (h.right r ⟨ht,hb⟩).regular hr

theorem Falling.eq (h : Falling b n t) : below b n = t := h.greatest.csSup_eq

theorem below_falling (h : firstRoot n < b) (hb : NegativeAt b n) :
    Falling b n (below b n) := by
  have top := ((positive_roots_compact n).inter_right (isClosed_Iic (a := b))).isGreatest_sSup
    ⟨firstRoot n,(firstRoot_least n).1,h.le⟩
  change IsGreatest _ (below b n) at top
  obtain ⟨⟨ht,hr⟩,hbt⟩ := top.1
  have le : below b n ≤ b := hbt
  refine ⟨ht,le.lt_of_ne (fun he => hb.regular (he ▸ hr)),hr,?_⟩
  rintro r ⟨hl,hu⟩
  by_contra hno
  obtain ⟨z,hz,hdet⟩ := root_between (ht.trans_le le) (ht.trans hl) hb hno
  rw [uIcc_of_ge hu] at hz
  exact (hl.trans_le hz.1).not_ge (top.2 ⟨⟨(ht.trans hl).trans_le hz.1,hdet⟩,hz.2⟩)

theorem Falling.after (h : Falling b n t) (hz : bulk b = 0) :
    Falling b (n+1) (below b (n+1)) := by
  have hs : firstRoot n ≤ t := (firstRoot_least n).2 ⟨h.pos,h.singular⟩
  exact below_falling ((firstRoot_strictAnti n.lt_succ_self).trans (hs.trans_lt h.lt))
    (negative_of_zero (h.pos.trans h.lt) hz _)

theorem Falling.step (h : Falling b n t) (g : Falling b (n+1) r) : t < r := by
  obtain ⟨u,hu⟩ := root_witness h.pos h.singular
  rcases lt_trichotomy t r with lt|eq|gt
  · exact lt
  · subst r
    obtain ⟨v,hv⟩ := root_witness g.pos g.singular
    exact (lt_irrefl (0:ℝ) (signed_step (site h.pos n) h.pos hu hv)).elim
  · obtain ⟨v,s,hv,hs⟩ := g.right t ⟨gt,h.lt.le⟩
    exact (hs.not_gt (signed_step (site h.pos n) h.pos hu hv)).elim

theorem falling_tail (hab : rootLimit < b) (hz : bulk b = 0) :
    ∀ᶠ n in atTop, Falling b n (below b n) := by
  filter_upwards [firstRoot_tendsto.eventually (Iio_mem_nhds hab)] with n hn
  exact below_falling hn (negative_of_zero (rootLimit_mem.1.trans_lt hab) hz n)

end
end Theory.KitaevCut.Turn
