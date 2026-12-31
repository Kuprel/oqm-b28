import EndpointEnvelope

/-!
# Two integer tables at a single size

It suffices to use two consecutive lengths starting at any even length
at least the square of the number of sites.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem shorten {u v : ℝ} {L R : ℕ} (h : L ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : 1 ≤ c) (he : u^R ≤ c*v^R) : u^L ≤ c*v^L := by
  rcases le_or_gt u v with h'|h'
  · exact (pow_le_pow_left₀ hu h' L).trans (le_mul_of_one_le_left (pow_nonneg hv _) hc)
  have hp := hv.trans_lt h'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,← mul_assoc] at he
  exact le_of_mul_le_mul_right (he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv h'.le d) (mul_nonneg (by linarith) (pow_nonneg hv _)))) (pow_pos hp _)

theorem finite_ratio (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hk : (n+3)^2 ≤ 2*k) (h : ratio2 α n k ≤ ratio2 β n k) :
    ringE β n ≤ ringE α n + 1/2 := by
  have he := h.trans (ratio2_upper hb n k)
  have ht := (ratio2_lower ha n k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratio2_pos ha n k).le he k) (by positivity))
  rw [← pow_mul] at ht
  have hu := shorten hk (root_nonneg ha n) (root_nonneg hb n)
    (by exact one_le_pow₀ (by norm_num)) ht
  rw [sq (n+3)] at hu
  have e := count_loss (by omega) (root_nonneg ha n) (root_nonneg hb n) (root_le_one hb n) hu
  unfold root at e
  have eqn : ((n+3:ℕ):ℝ) * ((1-2*ringE α n / ((n+3:ℕ):ℝ)) -
      (1-2*ringE β n / ((n+3:ℕ):ℝ))) = 2*ringE β n - 2*ringE α n := by
    field_simp
    ring
  rw [eqn] at e
  linarith

def Test (n : ℕ) : Prop := ∃ k : ℕ, (n+3)^2 ≤ 2*k ∧ Ordered n (2*k) ∧ Ordered n (2*k+1)

theorem Test.finite_bound (h : Test n) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) :
    ringE β n ≤ ringE α n + 1/2 := by
  obtain ⟨k,hk,h1,h2⟩ := h
  exact finite_ratio ha hb hk (ratio2_compare ha hb hab h1 h2)

def UnboundedTests : Prop := ∀ m : ℕ, ∃ n ≥ m, Test n

theorem UnboundedTests.density (h : UnboundedTests) : AntitoneOn densityE (Ioo (0:ℝ) (1/2)) := by
  intro α ha β hb hab
  rcases hab.eq_or_lt with e|hlt
  · exact le_of_eq (congrArg densityE e.symm)
  by_contra! he
  have hd := sub_pos.mpr he
  obtain ⟨m,hm⟩ := exists_nat_gt (19/(densityE β - densityE α))
  obtain ⟨n,hn,hp⟩ := h m
  have ht : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn.trans (by omega : n ≤ n+3)
  have hl := (div_lt_iff₀ hd).mp (hm.trans_le ht)
  have h1 := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).2
  have h2 := (abs_le.mp (ring_error (Ioo_subset_Icc_self hb) n)).1
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  linarith only [h1,h2,hl,hp.finite_bound ha hb hlt,
    mul_le_mul hs ha.2.le ha.1.le (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul hs hb.2.le hb.1.le (by norm_num : (0:ℝ) ≤ 2)]

theorem single_of_endpoints (h : UnboundedTests)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.2.eq_or_lt with rfl|hr
  · exact density_half
  have hx := hpos.trans_le ha.1
  have hle := h.density ⟨hpos,ha.1.trans_lt hr⟩ ⟨hx,hr⟩ ha.1
  exact le_antisymm (hle.trans_eq hp.1.2) (density_nonneg ⟨hx.le,hr.le⟩)

end
end Theory.KitaevPauli.Ring.Endpoint
