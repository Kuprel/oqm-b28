import Cut138
import H144TriGood

/-!
# Bounds on signed cuts from a certificate at ε = 0.144

Join two exclusion intervals at 0.144. Since the least determinant
root decreases with the number of bits, a bound at k bits covers every
shorter cut. The independent quadratic estimates use an explicit scale.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section
namespace Finite144

variable {b t c w : ℝ} {n N : ℕ}

theorem at144 :
    Estimate (18/125) (1329327175219/17592186044416) (1871295527/17592186044416) := by
  intro n hn v
  rcases eq_or_lt_of_le hn with rfl | h
  · have c := estimate120 6 le_rfl v
    have diff := charge_difference (by norm_num : (0:ℝ) < 3/25) (by norm_num : (0:ℝ) < 18/125) 6 v
    have sq := dot_self_nonneg (D (3/25) 6 *ᵥ v - (11/10:ℝ) • (D (18/125) 6 *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    push_cast at c diff ⊢
    linarith only [c, diff, sq, dot_self_nonneg v]
  · exact from_seven H144Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H144Tri.u = 72 by decide +kernel, show H144Tri.q = 125 by decide +kernel]; norm_num)
      (by rw [show H144Tri.d0 = 1871295527 by decide +kernel]; norm_num)
      (by rw [show H144Tri.c' = -1327455879692 by decide +kernel]; norm_num) h v

theorem root {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 750) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-18/125)^2 + 1871295527/17592186044416) <
      1329327175219/17592186044416 + 7*(1871295527/17592186044416)) :
    b < firstRoot n := by
  have prev : 18/125 < firstRoot k :=
    lt_of_lt_of_le (by norm_num : (18/125:ℝ) < 0.144561) (Finite138.first750 hi).le
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo at144 prev _ small
  nlinarith only [small, mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg (b-18/125))]

theorem first700 (hn : n+1 ≤ 700) : 0.14562503 < firstRoot n :=
  root (k := 699) (by decide) (by decide) (by omega) (by norm_num)

theorem first675 (hn : n+1 ≤ 675) : 0.14658422 < firstRoot n :=
  root (k := 674) (by decide) (by decide) (by omega) (by norm_num)

theorem first650 (hn : n+1 ≤ 650) : 0.14732057 < firstRoot n :=
  root (k := 649) (by decide) (by decide) (by omega) (by norm_num)

theorem first640 (hn : n+1 ≤ 640) : 0.14758616 < firstRoot n :=
  root (k := 639) (by decide) (by decide) (by omega) (by norm_num)

theorem first625 (hn : n+1 ≤ 625) : 0.14796511 < firstRoot n :=
  root (k := 624) (by decide) (by decide) (by omega) (by norm_num)

theorem first610 (hn : n+1 ≤ 610) : 0.14832717 < firstRoot n :=
  root (k := 609) (by decide) (by decide) (by omega) (by norm_num)

theorem first600 (hn : n+1 ≤ 600) : 0.14856172 < firstRoot n :=
  root (k := 599) (by decide) (by decide) (by omega) (by norm_num)

theorem first580 (hn : n+1 ≤ 580) : 0.14901944 < firstRoot n :=
  root (k := 579) (by decide) (by decide) (by omega) (by norm_num)

theorem first560 (hn : n+1 ≤ 560) : 0.1494675 < firstRoot n :=
  root (k := 559) (by decide) (by decide) (by omega) (by norm_num)

theorem first550 (hn : n+1 ≤ 550) : 0.14968956 < firstRoot n :=
  root (k := 549) (by decide) (by decide) (by omega) (by norm_num)

theorem first525 (hn : n+1 ≤ 525) : 0.15024323 < firstRoot n :=
  root (k := 524) (by decide) (by decide) (by omega) (by norm_num)

theorem first520 (hn : n+1 ≤ 520) : 0.15035417 < firstRoot n :=
  root (k := 519) (by decide) (by decide) (by omega) (by norm_num)

theorem first512 (hn : n+1 ≤ 512) : 0.1505321 < firstRoot n :=
  root (k := 511) (by decide) (by decide) (by omega) (by norm_num)

theorem first511 (hn : n+1 ≤ 511) : 0.15055439 < firstRoot n :=
  root (k := 510) (by decide) (by decide) (by omega) (by norm_num)

theorem first510 (hn : n+1 ≤ 510) : 0.15057669 < firstRoot n :=
  root (k := 509) (by decide) (by decide) (by omega) (by norm_num)

theorem first505 (hn : n+1 ≤ 505) : 0.15068837 < firstRoot n :=
  root (k := 504) (by decide) (by decide) (by omega) (by norm_num)

theorem first503 (hn : n+1 ≤ 503) : 0.15073313 < firstRoot n :=
  root (k := 502) (by decide) (by decide) (by omega) (by norm_num)

theorem first501 (hn : n+1 ≤ 501) : 0.15077795 < firstRoot n :=
  root (k := 500) (by decide) (by decide) (by omega) (by norm_num)

theorem first500 (hn : n+1 ≤ 500) : 0.15080039 < firstRoot n :=
  root (k := 499) (by decide) (by decide) (by omega) (by norm_num)

theorem first490 (hn : n+1 ≤ 490) : 0.15102566 < firstRoot n :=
  root (k := 489) (by decide) (by decide) (by omega) (by norm_num)

theorem first480 (hn : n+1 ≤ 480) : 0.15125288 < firstRoot n :=
  root (k := 479) (by decide) (by decide) (by omega) (by norm_num)

theorem first450 (hn : n+1 ≤ 450) : 0.15195001 < firstRoot n :=
  root (k := 449) (by decide) (by decide) (by omega) (by norm_num)

theorem first425 (hn : n+1 ≤ 425) : 0.15255439 < firstRoot n :=
  root (k := 424) (by decide) (by decide) (by omega) (by norm_num)

theorem first400 (hn : n+1 ≤ 400) : 0.15318691 < firstRoot n :=
  root (k := 399) (by decide) (by decide) (by omega) (by norm_num)

theorem first375 (hn : n+1 ≤ 375) : 0.15385481 < firstRoot n :=
  root (k := 374) (by decide) (by decide) (by omega) (by norm_num)

theorem first350 (hn : n+1 ≤ 350) : 0.15456656 < firstRoot n :=
  root (k := 349) (by decide) (by decide) (by omega) (by norm_num)

theorem first325 (hn : n+1 ≤ 325) : 0.1553324 < firstRoot n :=
  root (k := 324) (by decide) (by decide) (by omega) (by norm_num)

theorem first300 (hn : n+1 ≤ 300) : 0.15616509 < firstRoot n :=
  root (k := 299) (by decide) (by decide) (by omega) (by norm_num)

theorem signs503 (hn : n+1 ≤ 503) (hp : 0 < b) (hb : b ≤ 0.15073313) :
    NegativeAt b n ∧ (D b n).det ≠ 0 := by
  have neg : NegativeAt b n := negative_before_first hp (hb.trans_lt (first503 hn))
  exact ⟨neg,neg.regular⟩

theorem couplings503 {α : ℝ} (hn : n+1 ≤ 503)
    (hl : 100000000/215073313 ≤ α) (hu : α < 1/2) :
    NegativeAt (1/α-2) n ∧ (D (1/α-2) n).det ≠ 0 := by
  have ha : 0 < α := lt_of_lt_of_le (by norm_num) hl
  apply signs503 hn
  · exact sub_pos.mpr ((lt_div_iff₀ ha).mpr (by linarith))
  · exact sub_le_iff_le_add.mpr ((div_le_iff₀ ha).mpr (by linarith))

theorem below465 (hn : n+1 ≤ 511) (hp : 0 < b) (hb : b ≤ 14/93) :
    NegativeAt b n ∧ (D b n).det ≠ 0 := by
  have neg : NegativeAt b n := negative_before_first hp
    (lt_of_le_of_lt (by linarith : b ≤ 0.15055439) (first511 hn))
  exact ⟨neg,neg.regular⟩

/-- Complete the square at a freely chosen scale t greater than one. -/
theorem scaled (hw : w ≤ 0.012) (ht : 1 < t) (hc : c ≤ 0.05)
    (test : t*(t-1)*c + t*(N:ℝ)*(w)^2 ≤
      (t-1)*(1329327175219/17592186044416 - 1871295527/17592186044416*((N:ℝ)-7)))
    (hn : n+1 ≤ N) (hl : 0.144-w ≤ b) (hu : b ≤ 0.144+w) (v : Cube n → ℝ) :
    c * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have hb : 0 < b := by linarith
  have vn := dot_self_nonneg v
  by_cases hk : 6 ≤ n
  · have count : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
    have near : |18/125-b| ≤ w := by rw [abs_le]; constructor <;> linarith
    have est := at144 n hk v
    have diff : q (D (18/125) n - D b n) v ≤ (N:ℝ) * (w)^2 * (v ⬝ᵥ v) := by
      rw [charge_difference (by norm_num) hb, ←sq_abs (18/125-b)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul count
        (pow_le_pow_left₀ (abs_nonneg _) near 2) (sq_nonneg _) (by positivity)) vn
    have sq := dot_self_nonneg (D (18/125) n *ᵥ v - t • (D b n *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at est ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    have h1 : 0 < t-1 := by linarith
    have h2 : 0 < t := by linarith
    apply le_of_mul_le_mul_left _ (mul_pos h2 h1)
    linarith only [sq, mul_le_mul_of_nonneg_left diff h2.le,
      mul_le_mul_of_nonneg_left est h1.le, mul_le_mul_of_nonneg_right test vn,
      mul_le_mul_of_nonneg_right count (mul_nonneg h1.le vn)]
  · have bound : (n:ℝ)+1 ≤ 6 := by exact_mod_cast (by omega : n+1 ≤ 6)
    have up : b ≤ 0.156 := by linarith
    have last := (mul_le_mul_of_nonneg_right bound hb.le).trans
      (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 6))
    have tmp := mul_le_mul (show 1-0.156 ≤ 1-b by linarith)
      (show 1-6*(0.156) ≤ 1-((n:ℝ)+1)*b by linarith) (by norm_num) (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith : c ≤ (1-b)*(1-((n:ℝ)+1)*b)) vn).trans
      (short_lower hb n v)

theorem edge503 (hn : n+1 ≤ 503) (hl : 13726687/100000000 ≤ b) (hu : b ≤ 15073313/100000000)
    (v : Cube n → ℝ) : (389/20000000000000000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 1082743856871/1000000) (w := 673313/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem wide503 (hn : n+1 ≤ 503) (hl : 13727/100000 ≤ b) (hu : b ≤ 15073/100000)
    (v : Cube n → ℝ) : (4947/1000000000000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 268362043/125000) (w := 673/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center503 (hn : n+1 ≤ 503) (hl : 71/500 ≤ b) (hu : b ≤ 73/500)
    (v : Cube n → ℝ) : (563/50000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 1422553/1000000) (w := 1/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center512 (hn : n+1 ≤ 512) (hl : 71/500 ≤ b) (hu : b ≤ 73/500)
    (v : Cube n → ℝ) : (1051/100000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 90081/62500) (w := 1/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center600 (hn : n+1 ≤ 600) (hl : 71/500 ≤ b) (hu : b ≤ 73/500)
    (v : Cube n → ℝ) : (3937/1000000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 445181/250000) (w := 1/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem at465 (hn : n+1 ≤ 503) (hl : 1598/11625 ≤ b) (hu : b ≤ 14/93)
    (v : Cube n → ℝ) : (961/50000000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 8610069/250000) (w := 76/11625) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center400 (hn : n+1 ≤ 400) (hl : 141/1000 ≤ b) (hu : b ≤ 147/1000)
    (v : Cube n → ℝ) : (1531/100000) * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 742447/500000) (w := 3/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

end Finite144
end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.at144
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.root
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first700
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first675
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first650
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first640
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first625
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first610
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first600
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first580
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first560
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first550
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first525
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first520
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first512
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first511
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first510
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first505
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first501
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first500
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first490
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first480
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first450
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first425
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first400
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first375
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first350
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first325
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.first300
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.signs503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.couplings503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.below465
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.scaled
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.edge503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.wide503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.center503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.center512
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.center600
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.at465
#audit_theorem Theory.KitaevCut.Count.Lift.Finite144.center400
