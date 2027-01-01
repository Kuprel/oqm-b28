import OddsSign

/-!
# Positive and negative intervals cut out by the extreme roots
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem increases (ht : 0 < t) : StrictMono (fun n => signed n t) :=
  signed_strictMono ht fun n => ⟨mode n t,mode_good ht n⟩

theorem below (ht : 0 < t) (h : t < firstRoot n) : signed n t < 0 := by
  obtain ⟨v,s,hv,hs⟩ := negative_before_first ht h
  exact (eig_unique (site ht n).dsym (mode_pos ht n) hv.nonneg hv.ne
    (mode_good ht n).eig hv.eig).trans_lt hs

theorem above (ht : lastRoot n < t) : 0 < signed n t := by
  have hp := (lastRoot_greatest n).1.1.trans ht
  by_contra! h
  rcases h.eq_or_lt with he|he
  · have hs := (mode_good hp n).eig
    rw [he,zero_smul] at hs
    have hd : (D t n).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨_,(mode_good hp n).ne,hs⟩
    exact ht.not_ge ((lastRoot_greatest n).2 ⟨hp,hd⟩)
  obtain ⟨z,hz,hz'⟩ := NegativeAt.later hp
    (show NegativeAt t n from ⟨_,_,mode_good hp n,he⟩)
  exact (ht.trans hz.1).not_ge ((lastRoot_greatest n).2 ⟨hp.trans hz.1,hz'⟩)

theorem left_sign (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : x < point n (firstRoot n)) : chosen n x < 0 := by
  obtain ⟨ht,he⟩ := radius_at hn hx
  have hr := (firstRoot_least n).1
  apply below ht
  rw [← reflects hn ht hr.1,he,fixed_zero hr.1 (zero_of_singular hr.2 (mode_good hr.1 n))]
  exact h

theorem right_sign (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : point n (lastRoot n) < x) : 0 < chosen n x := by
  obtain ⟨ht,he⟩ := radius_at hn hx
  have hr := (lastRoot_greatest n).1
  apply above
  rw [← reflects hn hr.1 ht,he,fixed_zero hr.1 (zero_of_singular hr.2 (mode_good hr.1 n))]
  exact h

theorem earlier (hn : 0 < n) (hm : m < n) (hu : firstRoot m < 1) :
    0 < chosen n (point n (firstRoot m)) := by
  have hr := (firstRoot_least m).1
  apply (same_sign hn hr.1 hu).2.mp
  exact (zero_of_singular hr.2 (mode_good hr.1 m)).symm.trans_lt (increases hr.1 hm)

theorem later (hn : 0 < n) (hm : n < m) (hu : lastRoot m < 1) :
    chosen n (point n (lastRoot m)) < 0 := by
  have hr := (lastRoot_greatest m).1
  apply (same_sign hn hr.1 hu).1.mp
  exact (increases hr.1 hm).trans_eq (zero_of_singular hr.2 (mode_good hr.1 m))

end
end Theory.KitaevCut.Odds
