import SourcePolyColumn

/-!
# An adjacent test with signed numerator coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.SourcePoly
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

variable {A B : ℕ → ℝ}

structure Ordered (m : ℕ) (A B : ℕ → ℝ) : Prop where
  length : 0 < m
  pos : ∀ i < m, 0 < B i
  stop : B m = 0
  last : 0 < A m
  step : ∀ i < m, A i * B (i+1) ≤ A (i+1) * B i

theorem Ordered.positive (h : Ordered m A B) (ht : 0 < t) : 0 < poly m B t := by
  rw [poly,sum_range_succ,h.stop,mul_zero,add_zero]
  exact sum_pos (fun i hi => mul_pos (pow_pos ht _) (h.pos _ (Finset.mem_range.mp hi)))
    ⟨0,Finset.mem_range.mpr h.length⟩

theorem Ordered.pair (h : Ordered m A B) (hi : i ≤ j) (hj : j ≤ m) :
    A i * B j ≤ A j * B i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j < m := by omega
    have w : 0 ≤ B (j+1) := by
      rcases hj.eq_or_lt with he|hl
      · rw [he,h.stop]
      exact (h.pos _ hl).le
    have u := mul_le_mul_of_nonneg_right (ih hj'.le) w
    have v := mul_le_mul_of_nonneg_right (h.step _ hj') (h.pos i (by omega)).le
    apply le_of_mul_le_mul_right _ (h.pos _ hj')
    linarith only [u,v]

theorem power_pair (ha : 0 < a) (hab : a < b) (hi : i ≤ j) :
    a^j * b^i ≤ a^i * b^j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e := pow_le_pow_left₀ ha.le hab.le l
  have h := ha.trans hab
  rw [pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ a^i*b^i)]

theorem Ordered.cross (h : Ordered m A B) (ha : 0 < a) (hab : a < b) :
    poly m A a * poly m B b < poly m A b * poly m B a := by
  let f := fun i j => (A j * B i - A i * B j) * (a^i*b^j - a^j*b^i)
  have nn : ∀ i ∈ range (m+1), ∀ j ∈ range (m+1), 0 ≤ f i j := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rcases le_total i j with e|e
    · exact mul_nonneg (sub_nonneg.mpr (h.pair e (by omega)))
        (sub_nonneg.mpr (power_pair ha hab e))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.pair e (by omega)))
      (sub_nonpos.mpr (power_pair ha hab e))
  have gt : 0 < ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), f i j := by
    have hz : 0 ∈ range (m+1) := Finset.mem_range.mpr (by omega)
    refine sum_pos' (fun i hi => sum_nonneg (nn i hi))
      ⟨0,hz,sum_pos' (nn 0 hz) ⟨m,Finset.mem_range.mpr (by omega),?_⟩⟩
    simp only [f,h.stop,mul_zero,sub_zero,pow_zero,one_mul,mul_one]
    exact mul_pos (mul_pos h.last (h.pos _ h.length))
      (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le h.length.ne'))
  have e (i j : ℕ) : f i j =
      (a^i * B i) * (b^j * A j) - (a^i * A i) * (b^j * B j) +
      (b^i * A i) * (a^j * B j) - (b^i * B i) * (a^j * A j) := by
    unfold f
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at gt
  unfold poly
  linarith only [gt]

theorem Ordered.strict (h : Ordered m A B) : StrictMonoOn
    (fun t => poly m A t / poly m B t) (Ioi 0) := by
  intro a ha b hb hab
  exact (div_lt_div_iff₀ (h.positive ha) (h.positive hb)).2 (h.cross ha hab)

end
end Theory.KitaevCut.SourcePoly
