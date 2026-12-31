import PathGapEnergy

/-!
# Gaps between selected indices

With N = n+3 the spacing of the possible centres is 1/(4 N^2).
The integer test asks for a selected index to the left of each positive
selected index within the specified distance. It allows missing indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def Gaps (n d : ℕ) : Prop := ∀ j, Selected n j → 0 < j →
  ∃ i < j, Selected n i ∧ d * (j-i) < 4 * steps n

def Close (n : ℕ) (ε : ℝ) : Prop := ∀ j, Selected n j → 0 < j →
  ∃ i < j, Selected n i ∧ center n i - center n j < ε

def Shrink : Prop := ∀ d : ℕ, 0 < d → ∀ m : ℕ, ∃ n ≥ m, Gaps n d

def EventuallyShrink : Prop := ∀ d : ℕ, 0 < d → ∃ m : ℕ, ∀ n ≥ m, Gaps n d

theorem zero_selected (n : ℕ) : Selected n 0 := by
  have ha : (1/2:ℝ) ∈ Ioc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨j,hj,he⟩ := large_term ha density_half n
  have h : j = 0 := by
    by_contra hn
    have ht : term n j (1/2) = 0 := by
      rw [term,profile,show (1:ℝ)-2*(1/2) = 0 by norm_num,zero_pow hn,zero_mul,mul_zero]
    rw [ht] at he
    exact he.not_gt (by positivity)
  subst j
  exact select_large (Ioc_subset_Icc_self ha) hj he

theorem center_order (n : ℕ) : StrictAnti (center n) := by
  intro i j hij
  have hf : fraction n i < fraction n j :=
    div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast trials_pos n)
  unfold center
  linarith

theorem distance_id (n : ℕ) (hij : i ≤ j) :
    center n i - center n j = ((j-i:ℕ):ℝ)/(4 * (steps n:ℝ)) := by
  rw [Nat.cast_sub hij]
  unfold center fraction trials
  have ht : (0:ℝ) < steps n := by unfold steps; positivity
  push_cast
  field_simp
  ring

theorem gaps_iff {d : ℕ} (hd : 0 < d) (n : ℕ) : Gaps n d ↔ Close n (1/d) := by
  have ht : (0:ℝ) < steps n := by unfold steps; positivity
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have eq (i j : ℕ) (hij : i < j) : d * (j-i) < 4 * steps n ↔
      center n i - center n j < 1/(d:ℝ) := by
    rw [distance_id n hij.le,div_lt_div_iff₀ (by positivity) hp,one_mul,mul_comm _ (d:ℝ)]
    exact_mod_cast Iff.rfl
  constructor
  · intro h j hj hj0
    obtain ⟨i,hij,hi,he⟩ := h j hj hj0
    exact ⟨i,hij,hi,(eq i j hij).mp he⟩
  intro h j hj hj0
  obtain ⟨i,hij,hi,he⟩ := h j hj hj0
  exact ⟨i,hij,hi,(eq i j hij).mpr he⟩

theorem Close.fill (h : Close n ε) (he : 0 < ε) (ha : α ≤ 1/2)
    (hj : Selected n j) (hc : center n j ≤ α) :
    ∃ i, Selected n i ∧ α ≤ center n i ∧ center n i - α < ε := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases hc.eq_or_lt with heq|hlt
    · exact ⟨j,hj,heq.ge,by linarith⟩
    have h0 : 0 < j := Nat.pos_of_ne_zero (by
      intro hj0
      rw [hj0,center_zero] at hlt
      exact hlt.not_ge ha)
    obtain ⟨i,hij,hi,hi'⟩ := h j hj h0
    rcases le_total (center n i) α with hl|hr
    · exact ih i hij hi hl
    exact ⟨i,hi,hr,by linarith⟩

theorem Shrink.close (h : Shrink) (he : 0 < ε) (m : ℕ) :
    ∃ n ≥ m, Close n ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (d:ℝ) := (one_div_pos.mpr he).trans hd
  have hs : 0 < d := by exact_mod_cast hp
  have h1 : 1/(d:ℝ) < ε := by
    rw [div_lt_iff₀ hp]
    rw [div_lt_iff₀ he] at hd
    linarith
  obtain ⟨n,hn,hg⟩ := h d hs m
  refine ⟨n,hn,fun j hj hj0 => ?_⟩
  obtain ⟨i,hij,hi,hl⟩ := (gaps_iff hs n).mp hg j hj hj0
  exact ⟨i,hij,hi,hl.trans h1⟩

theorem EventuallyShrink.shrink (h : EventuallyShrink) : Shrink := by
  intro d hd m
  obtain ⟨k,hk⟩ := h d hd
  exact ⟨max m k,le_max_left _ _,hk _ (le_max_right _ _)⟩

end
end Theory.KitaevPauli.Ring.PathGap
