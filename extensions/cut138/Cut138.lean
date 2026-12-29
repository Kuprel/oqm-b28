import Nine047
import H138TriGood

/-!
# Bounds on signed cuts from a certificate at ε = 0.138

Join two exclusion intervals at 0.135566. Since the least determinant
root decreases with the number of bits, a bound at k bits covers every
shorter cut. The independent quadratic estimates use an explicit scale.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section
namespace Finite138

variable {b t c w : ℝ} {n N : ℕ}

theorem at138 :
    Estimate (69/500) (1734847358003/17592186044416) (1570388537/17592186044416) := by
  intro n hn v
  rcases eq_or_lt_of_le hn with rfl | h
  · have c := estimate120 6 le_rfl v
    have diff := charge_difference (by norm_num : (0:ℝ) < 3/25) (by norm_num : (0:ℝ) < 69/500) 6 v
    have sq := dot_self_nonneg (D (3/25) 6 *ᵥ v - (11/10:ℝ) • (D (69/500) 6 *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    push_cast at c diff ⊢
    linarith only [c, diff, sq, dot_self_nonneg v]
  · exact from_seven H138Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H138Tri.u = 69 by decide +kernel, show H138Tri.q = 125 by decide +kernel]; norm_num)
      (by rw [show H138Tri.d0 = 1570388537 by decide +kernel]; norm_num)
      (by rw [show H138Tri.c' = -1733276969466 by decide +kernel]; norm_num) h v

theorem root {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 1042) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-69/500)^2 + 1570388537/17592186044416) <
      1734847358003/17592186044416 + 7*(1570388537/17592186044416)) :
    b < firstRoot n := by
  have prev : 0.135566 < firstRoot k :=
    nine_first (k := 1041) (by decide) (by decide) (by omega) (by norm_num)
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo at138 prev _ small
  have bound : (k:ℝ)+1 ≤ 1042 := by exact_mod_cast hi
  linarith only [bound]

theorem first1042 (hn : n+1 ≤ 1042) : 0.140444 < firstRoot n :=
  root (k := 1041) (by decide) (by decide) (by omega) (by norm_num)

theorem first1024 (hn : n+1 ≤ 1024) : 0.140765 < firstRoot n :=
  root (k := 1023) (by decide) (by decide) (by omega) (by norm_num)

theorem first1000 (hn : n+1 ≤ 1000) : 0.141158 < firstRoot n :=
  root (k := 999) (by decide) (by decide) (by omega) (by norm_num)

theorem first960 (hn : n+1 ≤ 960) : 0.141756 < firstRoot n :=
  root (k := 959) (by decide) (by decide) (by omega) (by norm_num)

theorem first900 (hn : n+1 ≤ 900) : 0.142582 < firstRoot n :=
  root (k := 899) (by decide) (by decide) (by omega) (by norm_num)

theorem first879 (hn : n+1 ≤ 879) : 1/7 < firstRoot n :=
  root (k := 878) (by decide) (by decide) (by omega) (by norm_num)

theorem first800 (hn : n+1 ≤ 800) : 0.143897 < firstRoot n :=
  root (k := 799) (by decide) (by decide) (by omega) (by norm_num)

theorem first750 (hn : n+1 ≤ 750) : 0.144561 < firstRoot n :=
  root (k := 749) (by decide) (by decide) (by omega) (by norm_num)

theorem first700 (hn : n+1 ≤ 700) : 0.145245 < firstRoot n :=
  root (k := 699) (by decide) (by decide) (by omega) (by norm_num)

theorem first600 (hn : n+1 ≤ 600) : 0.146725 < firstRoot n :=
  root (k := 599) (by decide) (by decide) (by omega) (by norm_num)

theorem first512 (hn : n+1 ≤ 512) : 0.1482255 < firstRoot n :=
  root (k := 511) (by decide) (by decide) (by omega) (by norm_num)

theorem first505 (hn : n+1 ≤ 505) : 0.148356 < firstRoot n :=
  root (k := 504) (by decide) (by decide) (by omega) (by norm_num)

theorem first503 (hn : n+1 ≤ 503) : 0.1483937 < firstRoot n :=
  root (k := 502) (by decide) (by decide) (by omega) (by norm_num)

theorem first500 (hn : n+1 ≤ 500) : 0.14845 < firstRoot n :=
  root (k := 499) (by decide) (by decide) (by omega) (by norm_num)

theorem first425 (hn : n+1 ≤ 425) : 0.15 < firstRoot n :=
  root (k := 424) (by decide) (by decide) (by omega) (by norm_num)

theorem first400 (hn : n+1 ≤ 400) : 14/93 < firstRoot n :=
  root (k := 399) (by decide) (by decide) (by omega) (by norm_num)

theorem signs503 (hn : n+1 ≤ 503) (hp : 0 < b) (hb : b ≤ 0.1483937) :
    NegativeAt b n ∧ (D b n).det ≠ 0 := by
  have neg : NegativeAt b n := negative_before_first hp (hb.trans_lt (first503 hn))
  exact ⟨neg,neg.regular⟩

theorem couplings503 {α : ℝ} (hn : n+1 ≤ 503)
    (hl : 10000000/21483937 ≤ α) (hu : α < 1/2) :
    NegativeAt (1/α-2) n ∧ (D (1/α-2) n).det ≠ 0 := by
  have ha : 0 < α := lt_of_lt_of_le (by norm_num) hl
  apply signs503 hn
  · exact sub_pos.mpr ((lt_div_iff₀ ha).mpr (by linarith))
  · exact sub_le_iff_le_add.mpr ((div_le_iff₀ ha).mpr (by linarith))

/-- Complete the square at a freely chosen scale t greater than one. -/
theorem scaled (hw : w ≤ 0.012) (ht : 1 < t) (hc : c ≤ 0.08)
    (test : t*(t-1)*c + t*(N:ℝ)*(w)^2 ≤
      (t-1)*(1734847358003/17592186044416 - 1570388537/17592186044416*((N:ℝ)-7)))
    (hn : n+1 ≤ N) (hl : 0.138-w ≤ b) (hu : b ≤ 0.138+w) (v : Cube n → ℝ) :
    c * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have hb : 0 < b := by linarith
  have vn := dot_self_nonneg v
  by_cases hk : 6 ≤ n
  · have count : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
    have near : |69/500-b| ≤ w := by rw [abs_le]; constructor <;> linarith
    have est := at138 n hk v
    have diff : q (D (69/500) n - D b n) v ≤ (N:ℝ) * (w)^2 * (v ⬝ᵥ v) := by
      rw [charge_difference (by norm_num) hb, ←sq_abs (69/500-b)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul count
        (pow_le_pow_left₀ (abs_nonneg _) near 2) (sq_nonneg _) (by positivity)) vn
    have sq := dot_self_nonneg (D (69/500) n *ᵥ v - t • (D b n *ᵥ v))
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
    have up : b ≤ 0.15 := by linarith
    have last := (mul_le_mul_of_nonneg_right bound hb.le).trans
      (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 6))
    have tmp := mul_le_mul (show 1-0.15 ≤ 1-b by linarith)
      (show 1-6*(0.15) ≤ 1-((n:ℝ)+1)*b by linarith) (by norm_num) (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith : c ≤ (1-b)*(1-((n:ℝ)+1)*b)) vn).trans
      (short_lower hb n v)

theorem wide503 (hn : n+1 ≤ 503) (hl : 1276063/10000000 ≤ b) (hu : b ≤ 1483937/10000000)
    (v : Cube n → ℝ) : 0.00000000000000019 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 16697625) (w := 103937/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem near503 (hn : n+1 ≤ 503) (hl : 12761/100000 ≤ b) (hu : b ≤ 14839/100000)
    (v : Cube n → ℝ) : 0.00000000688 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 2809) (w := 1039/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem inner503 (hn : n+1 ≤ 503) (hl : 13007/100000 ≤ b) (hu : b ≤ 14593/100000)
    (v : Cube n → ℝ) : 0.00305 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 4.22) (w := 793/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center503 (hn : n+1 ≤ 503) (hl : 17/125 ≤ b) (hu : b ≤ 7/50)
    (v : Cube n → ℝ) : 0.035438 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 1.238) (w := 1/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem wide512 (hn : n+1 ≤ 512) (hl : 6389/50000 ≤ b) (hu : b ≤ 7411/50000)
    (v : Cube n → ℝ) : 0.0000000155 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 1858) (w := 511/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem inner750 (hn : n+1 ≤ 750) (hl : 233/1750 ≤ b) (hu : b ≤ 1/7)
    (v : Cube n → ℝ) : 0.002178 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 3.85) (w := 17/3500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem inner879 (hn : n+1 ≤ 879) (hl : 233/1750 ≤ b) (hu : b ≤ 1/7)
    (v : Cube n → ℝ) : 0.0000000167 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 1115) (w := 17/3500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center1024 (hn : n+1 ≤ 1024) (hl : 17/125 ≤ b) (hu : b ≤ 7/50)
    (v : Cube n → ℝ) : 0.000599 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 3.613) (w := 1/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

theorem center1042 (hn : n+1 ≤ 1042) (hl : 17/125 ≤ b) (hu : b ≤ 7/50)
    (v : Cube n → ℝ) : 0.000205 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  scaled (t := 5.504) (w := 1/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn (by linarith) (by linarith) v

end Finite138
end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.at138
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.root
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first1042
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first1024
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first1000
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first960
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first900
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first879
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first800
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first750
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first700
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first600
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first512
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first505
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first500
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first425
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.first400
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.signs503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.couplings503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.scaled
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.wide503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.near503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.inner503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.center503
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.wide512
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.inner750
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.inner879
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.center1024
#audit_theorem Theory.KitaevCut.Count.Lift.Finite138.center1042
