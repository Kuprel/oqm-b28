import H122TriGood
import Scale047
import BandBracket
import H092TriGood
import H104TriGood
import H112TriGood
import H118TriGood

/-! Intermediate intervals for the first determinant root. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a b h d l r m : ℝ} {n N : ℕ}

theorem from_six {w : RawH} (hw : w.Good) (h₅ : w.h = 5) (ha : 0 < a)
    (eq₁ : w.ε = a) (eq₂ : (w.d0:ℝ)/2^44 = d) (eq₃ : -(w.c':ℝ)/2^44 = h)
    : Estimate a h d := by
  intro n hn v
  refine low_of_chain ha (fun ψ _ => ?_) v
  have low := (RawH.packed hw).unfold.low (by omega) (show w.h+1 ≤ n by omega) (ext ψ)
  rw [h₅] at low
  rw [eq₁, eq₂, ← neg_div, eq₃] at low
  rw [E_ext, sum_ext', mul_sum]
  push_cast at low
  convert low using 2
  ring

theorem bridge92 :
    Estimate (23/250) (3075625509051/8796093022208) (278312059/8796093022208) := by
  exact from_six H092Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H092Tri.u = 46 by decide +kernel, show H092Tri.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H092Tri.d0 = 556624118 by decide +kernel]; norm_num)
      (by rw [show H092Tri.c' = -6151251018102 by decide +kernel]; norm_num)

theorem bridge104 :
    Estimate (13/125) (2435848027883/8796093022208) (826094699/17592186044416) := by
  exact from_six H104Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H104Tri.u = 52 by decide +kernel, show H104Tri.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H104Tri.d0 = 826094699 by decide +kernel]; norm_num)
      (by rw [show H104Tri.c' = -4871696055766 by decide +kernel]; norm_num)

theorem bridge112 :
    Estimate (14/125) (2040781777405/8796093022208) (1126375409/17592186044416) := by
  exact from_six H112Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H112Tri.u = 56 by decide +kernel, show H112Tri.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H112Tri.d0 = 1126375409 by decide +kernel]; norm_num)
      (by rw [show H112Tri.c' = -4081563554810 by decide +kernel]; norm_num)

theorem bridge118 :
    Estimate (59/500) (3450569283719/17592186044416) (555231081/8796093022208) := by
  intro n hn v
  rcases eq_or_lt_of_le hn with rfl | h
  · have c := estimate110 6 le_rfl v
    have diff := charge_difference (by norm_num : (0:ℝ) < 11/100) (by norm_num : (0:ℝ) < 59/500) 6 v
    have sq := dot_self_nonneg (D (11/100) 6 *ᵥ v - (11/10:ℝ) • (D (59/500) 6 *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    push_cast at c diff ⊢
    linarith only [c, diff, sq, dot_self_nonneg v]
  · exact from_seven H118Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H118Tri.u = 59 by decide +kernel, show H118Tri.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H118Tri.d0 = 1110462162 by decide +kernel]; norm_num)
      (by rw [show H118Tri.c' = -3449458821557 by decide +kernel]; norm_num) h v

theorem bridge78 :
    Estimate (39/500) (7572698431488/17592186044416) (1513260083/17592186044416) :=
  estimate_of_node (NodeW.of W078_good (by decide +kernel))
    (by rw [show W078.liftNum.e = 39/500 by decide +kernel]; norm_num)
    (by rw [show W078.liftNum.d = 1513260083/17592186044416 by decide +kernel]; norm_num)
    (by rw [show W078.liftNum.q = -7572698431488/17592186044416 by decide +kernel]; norm_num)
    (by norm_num)

theorem first122 (hn : n+1 ≤ 2255) : 61/500 < firstRoot n := by
  have initial : 39/500 < firstRoot 2254 :=
    Band.limit_lower.trans_lt (rootLimit_lt 2254)
  have a : 17/200 < firstRoot 2254 :=
    advance (by norm_num) (by decide) bridge78 initial (by norm_num) (by norm_num)
  have b : 1/10 < firstRoot 2254 :=
    advance (by norm_num) (by decide) bridge92 a (by norm_num) (by norm_num)
  have c : 109/1000 < firstRoot 2254 :=
    advance (by norm_num) (by decide) bridge104 b (by norm_num) (by norm_num)
  have d : 29/250 < firstRoot 2254 :=
    advance (by norm_num) (by decide) bridge112 c (by norm_num) (by norm_num)
  have e : 61/500 < firstRoot 2254 :=
    advance (by norm_num) (by decide) bridge118 d (by norm_num) (by norm_num)
  exact e.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 2254))

theorem bridge122 :
    Estimate (61/500) (1517923584073/8796093022208) (1042847047/17592186044416) := by
  intro n hn v
  rcases eq_or_lt_of_le hn with rfl | h
  · have c := estimate120 6 le_rfl v
    have diff := charge_difference (by norm_num : (0:ℝ) < 3/25) (by norm_num : (0:ℝ) < 61/500) 6 v
    have sq := dot_self_nonneg (D (3/25) 6 *ᵥ v - (11/10:ℝ) • (D (61/500) 6 *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    push_cast at c diff ⊢
    linarith only [c, diff, sq, dot_self_nonneg v]
  · exact from_seven H122Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H122Tri.u = 61 by decide +kernel, show H122Tri.q = 125 by decide +kernel]; norm_num)
      (by rw [show H122Tri.d0 = 1042847047 by decide +kernel]; norm_num)
      (by rw [show H122Tri.c' = -3034804321099 by decide +kernel]; norm_num) h v

theorem first1245 (hn : n+1 ≤ 2255) : 249/2000 < firstRoot n := by
  have h : 249/2000 < firstRoot 2254 :=
    advance (by norm_num) (by decide) bridge122 (first122 (by decide)) (by norm_num) (by norm_num)
  exact h.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 2254))

theorem large_first {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 2255) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-63/500)^2 + 1157242711/17592186044416) <
      2711113152660/17592186044416 + 7*(1157242711/17592186044416)) : b < firstRoot n := by
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo scale126 (first1245 hi) _ small
  have bound : (k:ℝ)+1 ≤ 2255 := by exact_mod_cast hi
  linarith only [bound]

theorem sizes_large :
    (∀ n : ℕ, n+1 ≤ 2255 → 63831/500000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2254 → 12767/100000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2215 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2200 → 602/4699 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 1890 → 13/100 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 1483 → 62/469 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 441 → 1/7 < firstRoot n) := by
  exact ⟨fun _ _ => large_first (k := 2254) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => large_first (k := 2253) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => large_first (k := 2214) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => large_first (k := 2199) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => large_first (k := 1889) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => large_first (k := 1482) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => large_first (k := 440) (by decide) (by decide) (by omega) (by norm_num)⟩

theorem first2255 (hn : n+1 ≤ 2255) : 6383/50000 < firstRoot n :=
  lt_trans (by norm_num) (sizes_large.1 _ hn)

theorem free2255 (hn : n+1 ≤ 2255) (hb : 0 < b) (hi : b ≤ 6383/50000) :
    (D b n).det ≠ 0 := by
  intro hr
  exact (first2255 hn).not_ge (((firstRoot_least n).2 ⟨hb, hr⟩).trans hi)

theorem negative2255 (hn : n+1 ≤ 2255) (hb : 0 < b) (hi : b ≤ 6383/50000) :
    ∃ u s, Good (D b n) u s ∧ s < 0 :=
  negative_before_first hb (hi.trans_lt (first2255 hn))

theorem step_sign_free {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ℝ} {D T J : Matrix ι ι ℝ} [Nonempty ι] (h : Site e D T J) (he : 0 < e)
    (free : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ v, P e t D T *ᵥ v = 0 → v = 0)
    (h0 : ∃ u s, Good D u s ∧ s < 0) : ∃ u s, Good (P e 1 D T) u s ∧ s < 0 := by
  obtain ⟨u, s, hu, hs⟩ := h0
  have hu' : Good (P e 0 D T) (Sum.elim u 0) s := by
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rintro (x | x)
      · exact hu.nonneg x
      · exact le_rfl
    · rw [dot_sum]; simpa using hu.unit
    · rw [P, fromBlocks_mulVec]
      ext (x | x)
      · simp [hu.eig]
      · simp
    · refine le_trans ?_ (q_start h v)
      have a1 := hu.least (v ∘ Sum.inl)
      have a2 := hu.least (v ∘ Sum.inr)
      have a3 := dot_self_nonneg (v ∘ Sum.inr)
      rw [dot_sum]
      nlinarith [mul_nonneg he.le a3]
  refine sign_path (A := fun t => P e t D T) ?_ (fun t ht => ?_) (fun t ht a b c d hab hcd => ?_)
    (fun t ht a b hab => ?_) ⟨_, s, hu', hs⟩
  · unfold P
    exact continuous_const.matrix_fromBlocks (by fun_prop) (by fun_prop) continuous_const
  · rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact ⟨_, _, hu'⟩
    · exact exists_good (P_symm h t) (P_neg h (mul_pos hp he).le) (P_conn h (mul_pos hp he))
  · rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact (start_unique h he hu hab).symm.trans (start_unique h he hu hcd)
    · exact eig_unique (P_symm h t) (hab.pos (P_neg h (mul_pos hp he).le) (P_conn h (mul_pos hp he)))
        hcd.nonneg hcd.ne hab.eig hcd.eig
  · rintro rfl
    exact hab.ne (free t ht _ (by rw [hab.eig, zero_smul]))

theorem strict_of_free_tail
    (tail : ∀ n : ℕ, 2256 ≤ n+2 → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ v,
      P (6383/50000) t (D (6383/50000) n) (T n) *ᵥ v = 0 → v = 0) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  obtain ⟨_,_,_,p,hp,_⟩ := bracket
  have he : (0:ℝ) < 6383/50000 := by norm_num
  have sign (k : ℕ) : ∃ u s, Good (D (6383/50000) k) u s ∧ s < 0 := by
    induction k with
    | zero => exact negative2255 (by decide) he le_rfl
    | succ k ih =>
      by_cases ok : k+2 ≤ 2255
      · exact negative2255 ok he le_rfl
      · exact step_sign_free (site he k) he (tail k (by omega)) ih
  have zero : KitaevLimit.densityE (50000/106383) = 0 := by
    apply density_zero_of_trials (by norm_num) (by norm_num)
    rw [show (1-2*(50000/106383:ℝ))/(50000/106383) = 6383/50000 by norm_num]
    intro k
    obtain ⟨u, s, h, hs⟩ := sign k
    have := ground_ge he h
    refine ⟨u, h.unit, ?_⟩
    rw [q, h.eig, dotProduct_smul, smul_dotProduct, h.unit, smul_eq_mul, smul_eq_mul]
    nlinarith
  have up : p ≤ 50000/106383 := hp.2 ⟨⟨by norm_num, by norm_num⟩,zero⟩
  exact ⟨p, hp, up, up.trans_lt (by norm_num)⟩

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.first122
#audit_theorem Theory.KitaevCut.Count.Lift.first1245
#audit_theorem Theory.KitaevCut.Count.Lift.large_first
#audit_theorem Theory.KitaevCut.Count.Lift.sizes_large
#audit_theorem Theory.KitaevCut.Count.Lift.first2255
#audit_theorem Theory.KitaevCut.Count.Lift.free2255
#audit_theorem Theory.KitaevCut.Count.Lift.negative2255
#audit_theorem Theory.KitaevCut.Count.Lift.step_sign_free
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_free_tail
