import WordFractionWord

/-! A negative term requires loss of the retained part on both sides. -/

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

theorem no_bits (z : Cube n) : WordLength.parity n 0 z = 1 := by
  cases n <;> rfl

theorem insert_bit (i : ℕ) (z : Cube n) :
    WordLength.parity n (i+1) z = WordLength.spin n i z * WordLength.parity n i z := by
  induction n generalizing i with
  | zero => simp [WordLength.parity,WordLength.spin]
  | succ n ih =>
    cases i with
    | zero =>
      rcases z with z|z <;> simp [WordLength.parity,WordLength.spin,no_bits]
    | succ i =>
      rcases z with z|z
      · exact ih i z
      · change -WordLength.parity n (i+1) z = WordLength.spin n i z * -WordLength.parity n i z
        rw [ih,mul_neg]

theorem mark_freq (i : ℕ) (h : Both u) : P0 (F (mark n i u)) := by
  induction i with
  | zero =>
    have e : mark n 0 u = u := by ext z; rw [mark_at,no_bits,one_mul]
    rw [e]
    exact freq h
  | succ i ih =>
    have e : mark n (i+1) u = WordLength.Z i (mark n i u) := by
      funext z
      rw [mark_at,insert_bit,WordLength.Z,mark_at,mul_assoc]
    rw [e,FZ]
    exact ih.X i

theorem mark_pos (h : Both u) (k : Both v) (i : ℕ) : 0 ≤ mark n i u ⬝ᵥ v := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < 2^n)
  rw [← F_dot]
  exact (mark_freq _ h).dot (freq k)

theorem floor_all (h : Both u) (k : Both v) (i j : ℕ) :
    -(u ⬝ᵥ v) ≤ mark n i u ⬝ᵥ push n j v := by
  have a : -(u ⬝ᵥ WordLength.X j v) ≤ mark n i u ⬝ᵥ WordLength.X j v := by
    rw [← neg_dotProduct]
    refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right ?_ (k.1.X j z))
    rw [Pi.neg_apply,mark_at]
    rcases parity_pm i z with e|e
    · rw [e,one_mul]
      exact neg_le_self (h.1 z)
    · simp [e]
  exact (neg_le_neg (max_pair h.2 (k.2.X j))).trans a

theorem separate (h : Part (mark n i) v₁ u s) (k : Part (push n j) v₂ v t)
    (p : Both u) (q : Both v) :
    (s+t-1)*(u ⬝ᵥ v) ≤ mark n i u ⬝ᵥ push n j v := by
  have a := h.2.2.2 v q
  have b := k.2.2.2 u p
  rw [dotProduct_comm v u,dotProduct_comm v₂ u] at b
  have c := mark_pos h.2.2.1 k.2.1 i
  have e := h.2.1.1.dot (k.2.2.1.1.X j)
  rw [← push_at] at e
  have d := floor_all h.2.2.1 k.2.2.1 i j
  rw [map_sub,h.1,sub_dotProduct] at c
  rw [map_sub,k.1,dotProduct_sub] at e
  rw [map_sub,h.1,map_sub,k.1,sub_dotProduct,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,dotProduct_sub,dotProduct_sub] at d
  linarith only [a,b,c,d,e]

end
end Theory.KitaevCut.WordFraction
