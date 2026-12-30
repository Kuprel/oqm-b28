import SlopeInteger

/-!
# What is required in the limit

It is enough to have monotonicity on an unbounded set of sizes, even up
to a bounded additive error. The lower and upper endpoint hypotheses
are separated so the finite tests are not mistaken for a limit proof.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Slope
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Green
open scoped Fin.CommRing
noncomputable section

variable {p q α β : ℝ}

def band := Icc (129/1000 : ℝ) (174/1000)

def CompareAt (α β : ℝ) : Prop :=
  ∃ K : ℝ, ∀ m : ℕ, ∃ n ≥ m, scaled β n ≤ scaled α n + K

theorem transfer (h : CompareAt α β) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0) : densityE β = 0 := by
  obtain ⟨K,hK⟩ := h
  have hap := ha.1
  have hbp := hb.1
  by_contra he
  have hd : 0 < densityE β := lt_of_le_of_ne
    (density_nonneg (Ioo_subset_Icc_self hb)) (Ne.symm he)
  obtain ⟨m,hm⟩ := exists_nat_gt ((9 + (18/α^2 + K)*β^2/2)/densityE β)
  obtain ⟨n,hn,hc⟩ := hK m
  have bad : 9 + (18/α^2 + K)*β^2/2 < ((n+3:ℕ):ℝ)*densityE β :=
    (div_lt_iff₀ hd).mp (hm.trans_le (by exact_mod_cast show m ≤ n+3 by omega))
  have f := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).2
  rw [hz, mul_zero, sub_zero] at f
  have g := (abs_le.mp (ring_error (Ioo_subset_Icc_self hb) n)).1
  have le : scaled α n ≤ 18/α^2 := by
    unfold scaled
    field_simp
    linarith
  have hq := hc.trans (add_le_add_left le K)
  unfold scaled at hq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hq
  linarith

def Unbounded : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, StrictMonoOn (value n) band

theorem from_tests (h : ∀ m : ℕ, ∃ n ≥ m, ∃ d ≥ (696:ℤ), Cover n 516 d) :
    Unbounded := by
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,interval he⟩

def inverse (α : ℝ) := 1/α - 2

theorem inverse_mem (ha : (4601:ℝ)/10000 ≤ α) (hb : α ≤ 1000/2129) :
    inverse α ∈ band := by
  have h : 0 < α := by linarith
  constructor <;> unfold inverse <;> field_simp <;> linarith

theorem recover (α : ℝ) : parameter (inverse α) = α := by
  unfold parameter inverse
  rw [show 2 + (1/α - 2) = 1/α by ring, one_div_one_div]

theorem compare (h : Unbounded) (ha : (4601:ℝ)/10000 ≤ α)
    (hab : α < β) (hb : β ≤ 1000/2129) : CompareAt α β := by
  have hp : 0 < α := by linarith
  have he : inverse β < inverse α := by unfold inverse; linarith [one_div_lt_one_div_of_lt hp hab]
  refine ⟨0, fun m => ?_⟩
  obtain ⟨n,hn,hm⟩ := h m
  have d := hm (inverse_mem (ha.trans hab.le) hb) (inverse_mem ha (hab.le.trans hb)) he
  simp only [value, recover] at d
  exact ⟨n,hn,by simpa using d.le⟩

theorem restored (h : Unbounded) (hp : (4601:ℝ)/10000 ≤ p)
    (hz : densityE p = 0) (hq : q ≤ 1000/2129)
    (hu : ∀ α ∈ Icc q (1/2:ℝ), densityE α = 0)
    (hb : β ∈ Icc p (1/2:ℝ)) : densityE β = 0 := by
  rcases le_or_gt q β with hqβ|hβ
  · exact hu β ⟨hqβ,hb.2⟩
  rcases hb.1.eq_or_lt with rfl|hpb
  · exact hz
  have c := compare h hp hpb (hβ.le.trans hq)
  exact transfer c ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hz

end
end Theory.KitaevPauli.Ring.Slope
