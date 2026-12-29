import LiftBracket
import W110Good
import W120Good

/-! Iterate a finite chain estimate using two endpoint inequalities. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a h d b l : ℝ} {n : ℕ}

/-- Energy at a fixed parameter as a function of the number of free bits. -/
def Estimate (a h d : ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ v : Cube n → ℝ, (h - d*((n:ℝ)-6)) * (v ⬝ᵥ v) ≤ q (D a n) v

theorem estimate_of_node {w : NumW} (hw : NodeW w)
    (eq₁ : (w.e:ℝ) = a) (eq₂ : (w.d:ℝ) = d) (eq₃ : (w.q:ℝ) = -h) (ha : 0 < a) :
    Estimate a h d := by
  intro n hn v
  obtain ⟨_,⟨H⟩⟩ := hw
  refine low_of_chain ha (fun ψ _ => ?_) v
  have low := H.low (by linarith) hn (ext ψ)
  rw [eq₁, eq₂, eq₃] at low
  rw [E_ext, sum_ext', mul_sum]
  push_cast at low
  convert low using 2
  ring

/-- To exclude roots in a longer interval it suffices to check its two endpoints.
The two checks allow a center outside the interval. -/
theorem advance (ha : 0 < a) (hn : 6 ≤ n) (est : Estimate a h d)
    (prev : l < firstRoot n)
    (left : ((n:ℝ)+1)*((l-a)^2+d) < h+7*d)
    (right : ((n:ℝ)+1)*((b-a)^2+d) < h+7*d) :
    b < firstRoot n := by
  by_contra! bad
  obtain ⟨pos,root⟩ := (firstRoot_least n).1
  have far : h+7*d ≤ ((n:ℝ)+1)*((firstRoot n-a)^2+d) := by
    linarith only [root_distance ha pos (est n hn) root]
  rcases le_total (firstRoot n) a with le | le
  · have sq : (firstRoot n-a)^2 ≤ (l-a)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr prev.le) (show 0 ≤ 2*a - firstRoot n - l by linarith)]
    exact left.not_ge (far.trans (mul_le_mul_of_nonneg_left (add_le_add_left sq _) (by positivity)))
  · have sq : (firstRoot n-a)^2 ≤ (b-a)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact right.not_ge (far.trans (mul_le_mul_of_nonneg_left (add_le_add_left sq _) (by positivity)))

theorem estimate110 :
    Estimate (11/100) (270928337403/1099511627776) (4546022797/17592186044416) :=
  estimate_of_node (NodeW.of W110_good (by decide +kernel))
    (by rw [show W110.liftNum.e = 11/100 by decide +kernel]; norm_num)
    (by rw [show W110.liftNum.d = 4546022797/17592186044416 by decide +kernel]; norm_num)
    (by rw [show W110.liftNum.q = -270928337403/1099511627776 by decide +kernel]; norm_num)
    (by norm_num)

theorem estimate120 :
    Estimate (3/25) (1691037639047/8796093022208) (352542019/1099511627776) :=
  estimate_of_node (NodeW.of W120_good (by decide +kernel))
    (by rw [show W120.liftNum.e = 3/25 by decide +kernel]; norm_num)
    (by rw [show W120.liftNum.d = 352542019/1099511627776 by decide +kernel]; norm_num)
    (by rw [show W120.liftNum.q = -1691037639047/8796093022208 by decide +kernel]; norm_num)
    (by norm_num)

/-- W072 excludes through 0.098. W110 extends the exclusion to 0.122. -/
theorem bridge615 (hn : n+1 ≤ 615) : 61/500 < firstRoot n := by
  have t : 49/500 < firstRoot 614 :=
    finite_first (k := 614) (by decide) le_rfl (by norm_num) (by norm_num)
  have u : 61/500 < firstRoot 614 :=
    advance (by norm_num) (by decide) estimate110 t (by norm_num) (by norm_num)
  exact u.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 614))

/-- W120 is centered inside the interval covered by the previous two bounds. -/
theorem beyond {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 615) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-3/25)^2 + 352542019/1099511627776) <
      1691037639047/8796093022208 + 7*(352542019/1099511627776)) : b < firstRoot n := by
  have prev : 3/25 < firstRoot k := lt_trans (by norm_num) (bridge615 hi)
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo estimate120 prev _ small
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)) small

theorem sizes047 :
    (∀ n : ℕ, n+1 ≤ 512 → 6/47 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 512 → 12769/100000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 505 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 414 → 62/469 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 230 → 1/7 < firstRoot n) := by
  have tight : ∀ n : ℕ, n+1 ≤ 512 → 12769/100000 < firstRoot n :=
    fun n hn => beyond (k := 511) (by decide) (by decide) (by omega) (by norm_num)
  exact ⟨fun n hn => lt_trans (by norm_num) (tight n hn), tight,
    fun n hn => beyond (k := 504) (by decide) (by decide) (by omega) (by norm_num),
    fun n hn => beyond (k := 413) (by decide) (by decide) (by omega) (by norm_num),
    fun n hn => beyond (k := 229) (by decide) (by decide) (by omega) (by norm_num)⟩

/-- A lower bound on the charge square itself, uniform through 502 sites
on a closed interval that includes parameters on both sides of the target. -/
theorem square502 (hl : 3/25 ≤ b) (hu : b ≤ 6383/50000)
    (hn : n+1 ≤ 502) (v : Cube n → ℝ) :
    b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have hb : 0 < b := by linarith
  have cube := pow_le_pow_left₀ hb.le hu 3
  have vn := dot_self_nonneg v
  have small := mul_le_mul_of_nonneg_right cube vn
  by_cases hk : 6 ≤ n
  · have bound : (n:ℝ) ≤ 501 := by exact_mod_cast (by omega : n ≤ 501)
    have c := estimate120 n hk v
    have diff := charge_difference (by norm_num : (0:ℝ) < 3/25) hb n v
    have d : q (D (3/25) n - D b n) v ≤ 502 * (6383/50000-3/25)^2 * (v ⬝ᵥ v) := by
      rw [diff, sub_sq_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (by norm_num)) vn
    have sq := dot_self_nonneg (D (3/25) n *ᵥ v - (16:ℝ) • (D b n *ᵥ v))
    rw [q, sub_mulVec] at d
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq d
    linarith only [c, d, sq, vn, small, mul_le_mul_of_nonneg_right bound vn]
  · have bound : (n:ℝ)+1 ≤ 6 := by exact_mod_cast (by omega : n+1 ≤ 6)
    have first : b^3/16 ≤ (1-b)*(1-((n:ℝ)+1)*b) := by
      have last := (mul_le_mul_of_nonneg_right bound hb.le).trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6))
      have tmp := mul_le_mul (show 1-6383/50000 ≤ 1-b by linarith)
        (show 1-6*(6383/50000) ≤ 1-((n:ℝ)+1)*b by linarith) (by norm_num) (by linarith)
      linarith only [cube,tmp]
    exact (mul_le_mul_of_nonneg_right first vn).trans (short_lower hb n v)

/-- A sufficient remaining estimate for the strict target at one fixed coupling. -/
theorem strict_of_tail
    (tail : ∀ n : ℕ, 503 ≤ n+1 → ∀ v : Cube n → ℝ,
      (6383/50000)^3/16 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  obtain ⟨_,_,_,p,hp,_⟩ := bracket
  have zero : KitaevLimit.densityE (50000/106383) = 0 := by
    apply density_zero_cubic (κ := (6383/50000)^3/16) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1-2*(50000/106383:ℝ))/(50000/106383) = 6383/50000 by norm_num]
    intro k v
    by_cases hk : k+1 ≤ 502
    · exact square502 (by norm_num) le_rfl hk v
    · exact tail k (by omega) v
  have up : p ≤ 50000/106383 := hp.2 ⟨⟨by norm_num, by norm_num⟩,zero⟩
  exact ⟨p, hp, up, up.trans_lt (by norm_num)⟩

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.bridge615
#audit_theorem Theory.KitaevCut.Count.Lift.beyond
#audit_theorem Theory.KitaevCut.Count.Lift.sizes047
#audit_theorem Theory.KitaevCut.Count.Lift.square502
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_tail
