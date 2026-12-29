import Kitaev.Cut.RootEnergy

/-!
# The two extreme finite roots

The smallest roots locate the end of the interval of zero density starting
at ε = 0. The largest roots locate the *first* zero in α, independently
of the shape of the intervening set.
-/
set_option autoImplicit false
namespace Theory.KitaevLimit
open Matrix ManyBitPauli UnsolvedTargets.Kitaev KitaevBound

theorem density_origin : densityE 0 = 1/2 := by
  have val (n : ℕ) : ringE 0 n = ((n+3 : ℕ) : ℝ) / 2 := by
    obtain ⟨_,v,hv,h⟩ := ring_bottom 0 n
    have zero : charge (n+3) 0 = bsum (n+3) := by simp [charge, bsum]
    rw [energy, zero, bsum_sq, smul_mulVec, smul_mulVec, one_mulVec, smul_smul] at h
    have eq := (smul_left_injective ℂ hv) h
    apply Complex.ofReal_inj.mp
    rw [← eq, Complex.ofReal_div, Complex.ofReal_natCast]
    norm_num; ring
  have r := KitaevPauli.ring_error (α := 0) ⟨le_rfl,by norm_num⟩ 0
  rw [val,mul_zero,abs_nonpos_iff] at r
  norm_num at r
  linarith

end Theory.KitaevLimit

namespace Theory.KitaevCut
open Matrix Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {e α p : ℝ}

theorem NegativeAt.regular (h : NegativeAt e n) : (D e n).det ≠ 0 := by
  rintro hr
  obtain ⟨u,s,hu,hs⟩ := h
  exact hs.ne (zero_of_singular hr hu)

theorem NegativeAt.later (he : 0 < e) (h : NegativeAt e n) :
    ∃ t ∈ Ioc e (1:ℝ), (D t n).det = 0 := by
  have lt : e < 1 := by
    obtain ⟨u,s,hu,hs⟩ := h
    linarith [ground_ge he hu]
  by_contra! none
  have free (z : ℝ) (hz : z ∈ Icc e 1) : (D z n).det ≠ 0 := by
    rcases hz.1.eq_or_lt with rfl | hlt
    · exact h.regular
    · exact none z ⟨hlt,hz.2⟩
  obtain ⟨u,s,hu,hs⟩ := continue_sign he lt.le n h fun z hz _ hv =>
    Matrix.eq_zero_of_mulVec_eq_zero (free z hz) hv
  linarith [ground_ge zero_lt_one hu]

/-- Largest positive determinant root, in the variable ε. -/
def lastRoot (n : ℕ) := sSup {z : ℝ | 0 < z ∧ (D z n).det = 0}

theorem lastRoot_greatest (n : ℕ) :
    IsGreatest {z : ℝ | 0 < z ∧ (D z n).det = 0} (lastRoot n) := by
  exact (positive_roots_compact n).isGreatest_sSup ⟨_,(firstRoot_least n).1⟩

theorem lastRoot_strictAnti : StrictAnti lastRoot := by
  apply strictAnti_nat_of_succ_lt
  intro n
  obtain ⟨he,hr⟩ := (lastRoot_greatest (n+1)).1
  have st := site he n
  have st' := site he (n+1)
  obtain ⟨u,s,hu⟩ := exists_good st.dsym st.neg st.conn
  obtain ⟨v,r,hv⟩ := exists_good st'.dsym st'.neg st'.conn
  have hn : NegativeAt (lastRoot (n+1)) n := by
    exact ⟨u,s,hu,(signed_step st he hu hv).trans_eq (zero_of_singular hr hv)⟩
  obtain ⟨t,ht,root⟩ := hn.later he
  exact ht.1.trans_le ((lastRoot_greatest n).2 ⟨he.trans ht.1,root⟩)

def lastLimit : ℝ := ⨅ n, lastRoot n

theorem lastRoot_bdd : BddBelow (range lastRoot) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (lastRoot_greatest n).1.1.le

theorem lastRoot_tendsto : Tendsto lastRoot atTop (𝓝 lastLimit) :=
  tendsto_atTop_ciInf lastRoot_strictAnti.antitone lastRoot_bdd

theorem lastLimit_lt (n : ℕ) : lastLimit < lastRoot n :=
  lt_of_le_of_lt (ciInf_le lastRoot_bdd (n+1)) (lastRoot_strictAnti n.lt_succ_self)

theorem lastLimit_zero : bulk lastLimit = 0 :=
  bulk_zero_of_roots tendsto_id lastRoot_tendsto fun n => (lastRoot_greatest n).1

theorem rootLimit_le_lastLimit : rootLimit ≤ lastLimit := by
  apply le_ciInf
  intro n
  exact (rootLimit_lt n).le.trans ((lastRoot_greatest n).2 (firstRoot_least n).1)

theorem le_lastLimit_of_zero (he : 0 < e) (hz : bulk e = 0) : e ≤ lastLimit := by
  apply le_ciInf
  intro n
  obtain ⟨z,hz',h⟩ := (negative_of_zero he hz n).later he
  exact hz'.1.le.trans ((lastRoot_greatest n).2 ⟨he.trans hz'.1,h⟩)

theorem of_coupling (ha : 0 < α) : 1/(2+(1-2*α)/α) = α := by
  have h : 2+(1-2*α)/α = 1/α := by field_simp; ring
  rw [h, one_div_one_div]

theorem zero_endpoint_le (ha : 0 < α) (hb : α ≤ 1/2) (hz : densityE α = 0) :
    1/(2+lastLimit) ≤ α := by
  have h := rootLimit_mem.1.trans rootLimit_le_lastLimit
  rcases hb.eq_or_lt with rfl|hb
  · exact (div_le_iff₀ (by positivity : 0 < 2+lastLimit)).mpr (by linarith)
  have hz' : bulk ((1-2*α)/α) = 0 := by rw [bulk, of_coupling ha, hz]
  have hi := le_lastLimit_of_zero (div_pos (by linarith) ha) hz'
  rw [div_le_iff₀ ha] at hi
  exact (div_le_iff₀ (by positivity : 0 < 2+lastLimit)).mpr (by linarith)

/-- The leftmost zero in the physical coupling. -/
theorem first_zero_from_roots :
    IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} (1/(2+lastLimit)) := by
  have h := rootLimit_mem.1.trans rootLimit_le_lastLimit
  have hb : 1/(2+lastLimit) ≤ 1/2 :=
    (div_le_iff₀ (by positivity : 0 < 2+lastLimit)).mpr (by linarith)
  refine ⟨⟨⟨by positivity,hb⟩,lastLimit_zero⟩,?_⟩
  rintro α ⟨⟨ha,hb⟩,hz⟩
  rcases ha.eq_or_lt with rfl | hα
  · rw [density_origin] at hz; norm_num at hz
  exact zero_endpoint_le hα hb hz

theorem first_zero_eq (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p = 1/(2+lastLimit) := hp.unique first_zero_from_roots

/-- The original B28 target as an exact test of the *largest* roots. -/
theorem target_iff (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p < 0.47 ↔ 6/47 < lastLimit := by
  have h := rootLimit_mem.1.trans rootLimit_le_lastLimit
  rw [first_zero_eq hp, div_lt_iff₀ (by positivity : 0 < 2+lastLimit)]
  constructor <;> intro hh <;> linarith

end
end Theory.KitaevCut
