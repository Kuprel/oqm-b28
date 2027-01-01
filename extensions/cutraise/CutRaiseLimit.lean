import CutRaiseEnergy

/-!
# Allowance for negative components in the single-transition question
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

/-- The common lower bound may grow with length, provided its square
is negligible compared with the number of terms. -/
def Along (t s : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (n : ℕ) (d : ℝ), 0 ≤ d ∧ (m:ℝ) * (d^2 + 1) ≤ (n:ℝ)+1 ∧
    (∀ u r, Good (D t n) u r → Floor u d) ∧
    (∀ v q, Good (D s n) v q → Floor v d)

theorem cost {r q d : ℝ} (ht : 0 < t) (hs : t < s) (hs' : s ≤ 1)
    (hu : Good (D t n) u r) (hv : Good (D s n) v q)
    (fu : Floor u d) (fv : Floor v d) (hd : 0 ≤ d) (hq : q < 0) :
    ((n:ℝ)+1) * bulk t ≤ 2 * (d^2+1) := by
  have hr : r ≤ d := by
    have h := mul_le_mul_of_nonneg_right (show s-t ≤ 1 by linarith) hd
    linarith only [comparison ht hs hu hv fu fv,h,hq]
  apply le_trans (bulk_bound ht hu)
  rcases le_total r 0 with hn|hp
  · have hb : -1 ≤ r := by linarith only [ht,ground_ge ht hu]
    nlinarith [sq_nonneg d]
  nlinarith [pow_le_pow_left₀ hp hr 2]

theorem Along.transfer (h : Along t s) (ht : 0 < t) (hs : t < s) (hs' : s ≤ 1)
    (hz : bulk s = 0) : bulk t = 0 := by
  have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have hd : 0 ≤ bulk t := density_nonneg ha
  by_contra! hbad
  have hb := lt_of_le_of_ne hd (Ne.symm hbad)
  obtain ⟨m,hm⟩ := exists_nat_gt (2/bulk t)
  obtain ⟨n,d,dp,large,fu,fv⟩ := h m
  obtain ⟨v,q,hv,hq⟩ := negative_of_zero (ht.trans hs) hz n
  have st := site ht n
  obtain ⟨u,r,hu⟩ := exists_good st.dsym st.neg st.conn
  have e := cost ht hs hs' hu hv (fu u r hu) (fv v q hv) dp hq
  have gt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp hm)
    (show 0 < d^2+1 by positivity)
  linarith only [e,gt,mul_le_mul_of_nonneg_right large hd]

theorem single {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (h : ∀ t, 0 < t → t < lastLimit → Along t lastLimit) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  have hl : 0 ≤ lastLimit := rootLimit_mem.1.trans rootLimit_le_lastLimit
  have hs : lastLimit ≤ 1 := (lastLimit_lt 0).le.trans
    (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  intro a ha
  rcases ha.1.eq_or_lt with he|hlt
  · exact he ▸ hp.1.2
  rcases ha.2.eq_or_lt with he|hr
  · rw [he]
    exact density_half
  rw [first_zero_eq hp] at hlt
  have ap : 0 < a := lt_trans (by positivity) hlt
  let t := (1-2*a)/a
  have ht : 0 < t := div_pos (by linarith) ap
  have ht' : t < lastLimit := by
    rw [div_lt_iff₀ (by positivity : 0 < 2+lastLimit)] at hlt
    exact (div_lt_iff₀ ap).mpr (by linarith)
  have hv := (h _ ht ht').transfer ht ht' hs lastLimit_zero
  rwa [bulk,show 1/(2+t) = a from of_coupling ap] at hv

end
end Theory.KitaevCut.Raising
