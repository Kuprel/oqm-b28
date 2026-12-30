import RenewalLocalMultiplier

/-!
# The unweighted pairing and its first-letter decomposition

The inputs to the pairing will be exponentially decaying. Removing one
bit and multiplying two such series preserve a margin of decay.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer
noncomputable section

variable {n : ℕ} {p q : Series}

abbrev Fast (p : Series) := Margin 1 p

theorem Stops.fast (h : Stops n p) : Fast p := by
  have hs : Short n p := by
    intro w hw
    apply h
    unfold depth at hw
    nlinarith
  exact ⟨2,by norm_num,hs.weighted 2⟩

theorem Fast.finite (hp : Fast p) : Weighted 1 p := by
  obtain ⟨r,hr,h⟩ := hp
  exact h.restrict (by norm_num) hr.le

theorem Fast.cat (hp : Fast p) (hq : Fast q) : Fast (p ⋆ᵣ q) := by
  obtain ⟨s,hs,hu⟩ := hp
  obtain ⟨t,ht,hv⟩ := hq
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs ht)
  have h1 : Margin r p := ⟨s,lt_of_lt_of_le hr' (min_le_left _ _),hu⟩
  have h2 := hv.restrict (show 0 ≤ r from by linarith)
    (le_trans hr'.le (min_le_right _ _))
  exact ⟨r,hr,(regular_left hr h1).stay hr h2⟩

theorem Fast.scaled (hp : Fast p) (a : ℝ) : Fast (a • p) := by
  obtain ⟨r,hr,h⟩ := hp
  exact ⟨r,hr,h.smul a⟩

theorem Fast.add (hp : Fast p) (hq : Fast q) : Fast (p+q) := by
  obtain ⟨s,hs,hu⟩ := hp
  obtain ⟨t,ht,hv⟩ := hq
  have h0 : 0 ≤ min s t := by linarith [lt_min hs ht]
  exact ⟨_,lt_min hs ht,(hu.restrict h0 (min_le_left _ _)).add
    (hv.restrict h0 (min_le_right _ _)) h0⟩

theorem Fast.tail (hp : Fast p) (i : Bool) : Fast (tailAt i p) := by
  obtain ⟨r,hr,h⟩ := hp
  have hx : AtMost r (amp r p) (tailAt i p) := by
    apply AtMost.of_words (amp_nonneg _ _)
    intro S
    have hb := (amp_ball h).words (S.image (List.cons i))
    rw [Finset.sum_image (by
      intro v _ w _ he
      exact (List.cons_eq_cons.mp he).2)] at hb
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro w _
    simp only [Lengths.point,tailAt,List.length_cons]
    rw [pow_succ' r w.length,_root_.mul_assoc r,mul_pow r]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr.le)
  exact ⟨r,hr,hx.weighted⟩

theorem coord_one (p : Series) : coord 1 p = p := by
  funext w
  simp [coord]

theorem pair_coord (r : ℝ) (p q : Series) : pair 1 (coord r p) (coord r q) = pair r p q := by
  simp only [pair,coord_one]

theorem pair_reverse (p q : Series) : pair 1 (reflected p) (reflected q) = pair 1 p q := by
  let e : Word ≃ Word := ⟨List.reverse,List.reverse,List.reverse_reverse,List.reverse_reverse⟩
  simp only [pair,coord_one]
  exact e.tsum_eq (fun w => p w * q w)

def prepend : Unit ⊕ (Bool × Word) ≃ Word where
  toFun
    | .inl _ => []
    | .inr (i,w) => i :: w
  invFun
    | [] => .inl ()
    | i :: w => .inr (i,w)
  left_inv := by rintro (_|⟨i,w⟩) <;> rfl
  right_inv := by rintro (_|⟨i,w⟩) <;> rfl

theorem pair_bits (hp : Fast p) (hq : Fast q) : pair 1 p q =
    p [] * q [] + (pair 1 (tailAt false p) (tailAt false q) +
      pair 1 (tailAt true p) (tailAt true q)) := by
  let f : Word → ℝ := fun w => p w * q w
  have hh : Summable f := by
    simpa only [coord_one] using pair_summable hp.finite hq.finite
  have hf := prepend.summable_iff.mpr hh
  have ha := hf.comp_injective Sum.inl_injective
  have hb := hf.comp_injective Sum.inr_injective
  have hc := (Summable.tsum_sum ha hb).trans (congrArg₂ (· + ·)
    (tsum_fintype _) hb.tsum_prod)
  rw [Fintype.sum_unique,tsum_bool] at hc
  simp only [pair,coord_one]
  exact (prepend.tsum_eq f).symm.trans hc

theorem along_one (hp : Stops n p) (q : Series) : pair 1 p q = along n p q := by
  simpa only [coord_one] using pair_along hp 1 q

end
end Theory.KitaevCut.Renewal.Ends
