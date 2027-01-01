import WordFractionLetter

/-! Iterating the retained fraction through arbitrary integer products. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordFraction
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

open WordLength
variable {M : Action n} {v₁ v₂ v₃ v₄ : V n}

theorem start_part (h : Both u) (e : M u = u) : Part M u u 1 := by
  refine ⟨e,h,?_,fun v _ => (one_mul (u ⬝ᵥ v)).le⟩
  rw [sub_self]
  exact empty n

theorem Part.next (hn : 3 ≤ n) (h : Ready M) (p : Part M u v s) (b : Bool) :
    ∃ z, Part M z (letter n b *ᵥ v) (s * rate n) := by
  obtain ⟨x,e,hx,hb,hc⟩ := one_step hn h p.2.1 p.1 b
  refine ⟨x,e,hx,?_,?_⟩
  · have k := plus (p.2.2.1.letter b) hb
    rw [mulVec_sub,sub_add_sub_cancel] at k
    exact k
  · intro y hy
    have f := p.2.2.2 _ (hy.letter b)
    rw [← letter_dot,← letter_dot] at f
    rw [mul_comm s,mul_assoc]
    exact (mul_le_mul_of_nonneg_left f (rate_nonneg (by omega))).trans (hc y hy)

theorem full_word (hn : 3 ≤ n) (h : Ready M) (p : Both u) (e : M u = u)
    (l : List Bool) : ∃ z, Part M z (output l u) (rate n ^ l.length) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.length_nil,pow_zero]
    exact ⟨u,start_part p e⟩
  | append_singleton l b ih =>
    obtain ⟨v,hv⟩ := ih
    rw [output_last,List.length_append,List.length_singleton,pow_succ]
    exact hv.next hn h b

end
end Theory.KitaevCut.WordFraction
