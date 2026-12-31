import AmplifiedOrder

/-!
# A power bound for the loss

Choose the first step at which the geometric term is small compared
with the loss. This gives a fixed positive power of the loss bounded
by the first-bond deficit, with no additive error.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def growth (t : ℝ) := (2*t+4)/(2*t)

theorem growth_pos (ht : 0 < t) : 0 < growth t := by unfold growth; positivity

theorem level_formula (ht : 0 < t) (k : ℕ) :
    8*(1+t)*level t k = t*(growth t ^ k - 1) := by
  induction k with
  | zero => rw [level,pow_zero]; ring
  | succ k ih =>
    have h : growth t * t = t+2 := by unfold growth; field_simp; ring
    rw [level,pow_succ,show (2*t+4)/(2*t) = growth t from rfl,mul_add,
      show 8*(1+t)*(1/(4*(1+t))) = 2 by field_simp; ring]
    linarith only [congrArg (fun x => growth t * x) ih,h]

theorem level_le_growth (ht : 0 < t) (k : ℕ) :
    4 * level t (k+1) ≤ growth t ^ k := by
  have e := level_formula ht (k+1)
  rw [pow_succ] at e
  have h : growth t * t = t+2 := by unfold growth; field_simp; ring
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(1+t) by positivity)).mp
  linarith only [e,congrArg (fun x => growth t ^ k * x) h,
    mul_nonneg ht.le (pow_nonneg (growth_pos ht).le k),ht]

theorem bracket_power (hx : 0 < x) (hx' : x ≤ 1) (hq : y < 1) :
    ∃ k : ℕ, y ^ (k+1) < x ∧ x ≤ y ^ k := by
  have h := exists_pow_lt_of_lt_one hx hq
  have a := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he,pow_zero] at a; exact False.elim (a.not_ge hx')
  | succ k =>
    exact ⟨k,by rwa [he] at a,le_of_not_gt (Nat.find_min h (by omega))⟩

theorem absorb_power (ht : 0 < t) (ha : 0 < a) (hb : 0 < 1+2*t-a)
    (hc : cap t a ≤ c) (hm : growth t * rate t a ^ m ≤ 1) (n : ℕ) :
    (loss t n / (1+c)) ^ (m+1) ≤ deficit t t n := by
  have cp := (cap_pos ht ha.le hb).trans_le hc
  have d := (deficit_bounds ht ht.le n).1
  obtain ⟨hn,hu⟩ := loss_range ht n
  rcases hn.eq_or_lt with h|h
  · rw [← h,zero_div,zero_pow (Nat.succ_ne_zero _)]
    exact d
  let x := loss t n / (1+c)
  have hx : 0 < x := by unfold x; positivity
  have ex : x * (1+c) = loss t n := div_mul_cancel₀ _ (by positivity)
  have hx' : x ≤ 1 :=
    (div_le_one (by positivity : 0 < 1+c)).mpr (by linarith only [cp,hu])
  obtain ⟨k,hl,hh⟩ := bracket_power hx hx' (rate_lt_one ht ha)
  have hr := rate_pos ht ha.le
  have hxk : x ≤ growth t ^ k * deficit t t n := by
    have hcap := mul_le_mul hc hl.le (pow_nonneg hr.le _) cp.le
    linarith only [ex,hcap,loss_control ht ha.le hb n (k+1),
      mul_le_mul_of_nonneg_right (level_le_growth ht k) d]
  have hk : x ^ m * growth t ^ k ≤ 1 := by
    calc
      _ ≤ (rate t a ^ k) ^ m * growth t ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hh m) (pow_nonneg (growth_pos ht).le _)
      _ = (growth t * rate t a ^ m) ^ k := by
        rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k m,mul_comm]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (growth_pos ht).le (pow_nonneg hr.le _)) hm
  change x ^ (m+1) ≤ _
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left hxk (pow_nonneg hx.le m)).trans
    (by rw [← mul_assoc];exact mul_le_of_le_one_left d hk)

end
end Theory.KitaevCut.Amplified
