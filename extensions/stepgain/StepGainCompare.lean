import StepGainLimit

/-!
# A comparison with a fixed positive-density coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem floor_of_tail {f : ℕ → ℝ} (hpos : ∀ i, 0 < f i)
    (h : ∃ c > 0, ∀ᶠ n in atTop, c < f n) :
    ∃ c > 0, ∀ n, c ≤ f n := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have a : ∀ k : ℕ, ∃ d > 0, d ≤ c ∧ ∀ n < k, d ≤ f n := by
    intro k
    induction k with
    | zero => exact ⟨c,hc,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨d,hd,hle,hb⟩ := ih
      refine ⟨min d (f k),lt_min hd (hpos _),le_trans (min_le_left _ _) hle,?_⟩
      intro n hn
      rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with he|hl
      · rw [he];exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hb _ hl)
  obtain ⟨d,hd,hle,hb⟩ := a N
  exact ⟨d,hd,fun n => (lt_or_ge n N).elim (hb n)
    (fun hn => le_trans hle (hN n hn).le)⟩

def FloorAt (t c : ℝ) : Prop :=
  0 < c ∧ ∀ n, c ≤ gain t n ∧ c ≤ weight n * inc t n

theorem floor_exists (ht : 0 < t) (hb : 0 < bulk t) : ∃ c, FloorAt t c := by
  obtain ⟨x,hx,h⟩ := floor_of_tail (fun n => gain_pos ht n) (separated ht hb)
  obtain ⟨y,hy,k⟩ := floor_of_tail (fun n => mul_pos (weight_pos n) (inc_pos ht n))
    (separated_inc ht hb)
  exact ⟨min x y,lt_min hx hy,fun n =>
    ⟨(min_le_left _ _).trans (h n),(min_le_right _ _).trans (k n)⟩⟩

/-- Add the ratios of the two changes. The second denominator has an
extra factor of the square root of the size. -/
def compareAt (a b : ℝ) (n : ℕ) :=
  gain b n / gain a n + inc b n / (weight n * inc a n)

theorem lower_compare (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    gain b n ≤ compareAt a b n := by
  exact le_add_of_le_of_nonneg (le_div_self (gain_pos hb n).le (gain_pos ha n) (gain_le ha n))
    (div_pos (inc_pos hb n) (mul_pos (weight_pos n) (inc_pos ha n))).le

theorem upper_compare (hc : FloorAt a c) (hb : 0 < b) (n : ℕ) :
    compareAt a b n ≤ (gain b n + inc b n) / c := by
  rw [compareAt,add_div]
  exact add_le_add
    (div_le_div_of_nonneg_left (gain_pos hb n).le hc.1 (hc.2 n).1)
    (div_le_div_of_nonneg_left (inc_pos hb n).le hc.1 (hc.2 n).2)

theorem compare_iff (ha : 0 < a) (hp : 0 < bulk a) (hb : 0 < b) :
    Summable (compareAt a b) ↔ bulk b = 0 := by
  obtain ⟨c,hc⟩ := floor_exists ha hp
  constructor
  · intro h
    apply (zero_iff_inc hb).mpr
    refine Summable.of_nonneg_of_le (fun i => (inc_pos hb i).le) ?_ h
    intro i
    apply le_trans _ (lower_compare ha hb i)
    rw [factor]
    exact le_mul_of_one_le_right (inc_pos hb i).le
      (by linarith [signal_ge hb i,signal_ge hb (i+1)])
  · intro hz
    exact Summable.of_nonneg_of_le
      (fun n => (gain_pos hb n).le.trans (lower_compare ha hb n))
      (upper_compare hc hb) (((finite_gain hb hz).add (finite_inc hb hz)).div_const c)

end
end Theory.KitaevCut.StepGain
