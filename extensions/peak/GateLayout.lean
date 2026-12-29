import GateCount

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {s B : ℕ}
section noise
variable {e C νq dν c0 c1 c2 : ℝ} {M : ℕ}
theorem con_gateD {K : ℕ} (N : GateCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2) (hK : K ≤ 79) (he : 0 < e) (ha : 0 < gateScale e) (hC : 0 ≤ C) (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c0+c1+c2)
    (hs : 4 ≤ s) (hM : s+871*B+16 = M) (j : ℕ) (i : ℤ) :
    (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x => conD s B j i x)
      (fun x => κκD νq dν (c0+c1+c2+9*νq-71*(νq+dν)) j (conD s B j i x)) (13/(800*2^j)^2*C) := by
  intro ψ hψ
  set F := chain (1+e) (by linarith) M with hF
  have hφ := ext_nonneg hψ
  have E0 : 0 ≤ F.E ψ := chain_pos he ψ
  have p2 : (0:ℝ) < 2^j := by positivity
  set b0 := min B (max (i*2^j) 0).toNat with hb0
  set m := min B (max (i*2^j+(2^j:ℕ)) 0).toNat - b0 with hm
  have p3 : (1:ℤ) ≤ ((2^j : ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hm1 : b0+m ≤ B := by omega
  have hm2 : m ≤ 2^j := by omega
  -- `k` does not depend on the word
  have ce' : ∃ k : ℝ, 0 ≤ k ∧ ∀ x, conD s B j i x = (k + ∑ t ∈ range m, blkD s B ((b0+t : ℕ):ℤ) x)/2^j := by
    refine ⟨∑ t ∈ range (2^j), if i*2^j+(t:ℤ) < 0 then 1 else 0, sum_nonneg fun t _ => by split_ifs <;> norm_num, fun x => ?_⟩
    have g : ∀ L : ℕ, ∑ t ∈ range L, blkD s B (i*2^j+t) x = (∑ t ∈ range L, if i*2^j+(t:ℤ) < 0 then (1:ℝ) else 0) +
        ∑ t ∈ range (min B (max (i*2^j+L) 0).toNat - b0), blkD s B ((b0+t : ℕ):ℤ) x := by
      intro L
      induction L with
      | zero => simp [hb0]
      | succ L ih =>
        rw [sum_range_succ, sum_range_succ, ih]
        generalize hA : i*2^j = a at *
        rcases lt_or_ge (a+(L:ℤ)) 0 with h | h
        · rw [show blkD s B (a+L) x = 1 by rw [blkD, ite_eq_left h], ite_eq_left h,
            show min B (max (a+(L:ℤ)) 0).toNat = min B (max (a+((L+1:ℕ):ℤ)) 0).toNat by push_cast; omega]
          ring
        · rcases lt_or_ge (a+(L:ℤ)) B with h2 | h2
          · rw [ite_eq_right (by omega), show min B (max (a+((L+1:ℕ):ℤ)) 0).toNat - b0 = (min B (max (a+(L:ℤ)) 0).toNat - b0) + 1 by push_cast; omega,
              sum_range_succ, show ((b0 + (min B (max (a+(L:ℤ)) 0).toNat - b0) : ℕ):ℤ) = a+L by push_cast; omega]
            ring
          · rw [ite_eq_right (by omega), show blkD s B (a+L) x = 0 by rw [blkD, ite_eq_right (by omega), ite_eq_right (by omega)],
              show min B (max (a+(L:ℤ)) 0).toNat = min B (max (a+((L+1:ℕ):ℤ)) 0).toNat by push_cast; omega]
            ring
    rw [con_eqD, g (2^j)]
  obtain ⟨k0, hk0, ce⟩ := ce'
  have bl : ∀ t < m, ∀ x, blkD s B ((b0+t : ℕ):ℤ) x = (∑ q ∈ range 800, emp (s+871*b0+(871*t+q)) 12 x)/800 := fun t ht x => by
    rw [blk_natD (by omega)]
    exact congrArg (fun z : ℝ => z/800) (sum_congr rfl fun q _ => congrArg (fun p => emp p 12 x) (reorder _ _ _ _ _))
  have K0 : ∀ x, 0 ≤ κκD νq dν (c0+c1+c2+9*νq-71*(νq+dν)) j (conD s B j i x) := fun x => by
    have := (con_memD (s := s) (B := B) j i x).1
    rw [κκD]
    exact mul_nonneg (by positivity) (inner_noise_nonneg j hν hd hc this)
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have : F.N (F.var fun x => conD s B j i x) ψ = 0 := by
      refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => ?_
      rw [Form.var, ce, ce, h0]; simp
    rw [this]
    exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (K0 x) (sq_nonneg _)) (mul_nonneg (by positivity) E0)
  · set S := s+871*b0 with hS
    set G := chain (gateWeight e) (by unfold gateWeight; have := div_pos he ha; linarith) M
    let changes (k : Fin (M+1)) (x : Fin (2^M)) :=
      ∑ p ∈ range (871*m-71), |emp (S+p) 12 x - emp (S+p) 12 (G.σ k x : ℕ)|
    have v : ∀ (k : Fin (M+1)) (x : Fin (2^M)), F.w k x * F.var (fun x => conD s B j i x) k x ≤
        13/(800*2^j)^2 * (gateScale e * (G.w k x * changes k x)) := by
      intro k x
      set y : ℕ := (F.σ k x : ℕ) with hy
      have y' : y = x ^^^ msk M k := rfl
      have D2 : |conD s B j i x - conD s B j i y| ≤ (∑ p ∈ range (871*m-71), |emp (S+p) 12 x - emp (S+p) 12 y|)/(800*2^j) := by
        have d : conD s B j i x - conD s B j i y = (∑ t ∈ range m, ∑ q ∈ range 800, (emp (S+(871*t+q)) 12 x - emp (S+(871*t+q)) 12 y))/(800*2^j) := by
          rw [ce, ce, ← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib,
            sum_congr rfl fun t ht => by rw [bl t (mem_range.1 ht), bl t (mem_range.1 ht), ← sub_div, ← sum_sub_distrib], ← sum_div, div_div]
        rw [d, abs_div, abs_of_pos (show (0:ℝ) < 800*2^j by positivity)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [inner_gaps (fun p => |emp (S+p) 12 x - emp (S+p) 12 y|) (show 871 = 800+71 from rfl) h0]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => abs_sum_le_sum_abs _ _).trans ?_)
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      set D := ∑ p ∈ range (871*m-71), |emp (S+p) 12 x - emp (S+p) 12 y|
      have D0 : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
      have D1 : F.w k x * D ≤ 13*gateScale e * G.w k x :=
        gate_weight (by omega) rfl he ha
      change F.w k x * (conD s B j i x - conD s B j i y)^2 ≤
        13/(800*2^j)^2 * (gateScale e * (G.w k x * D))
      rw [← sq_abs]
      calc
        _ ≤ F.w k x * (D/(800*2^j))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) D2 2) (F.w_nonneg _ _)
        _ = 1/(800*2^j)^2 * (F.w k x * D * D) := by ring
        _ ≤ 1/(800*2^j)^2 * (13*gateScale e * G.w k x * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D1 D0) (by positivity)
        _ = _ := by ring
    have h1 : F.N (F.var (fun x => conD s B j i x)) ψ ≤
        13/(800*2^j)^2 * (gateScale e * G.N changes ψ) := by
      unfold Form.N
      simp only [mul_sum]
      refine sum_le_sum fun k _ => sum_le_sum fun x _ => ?_
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (v k x) (mul_nonneg (hψ x) (hψ (F.σ k x)))) (show (0:ℝ) ≤ 2 by norm_num)
      exact h.trans_eq (by change _ = 13/(800*2^j)^2 * (gateScale e *
        (G.w k x * changes k x * (ψ x * ψ (F.σ k x))/2)); ring)
    have q : gateScale e * G.N changes ψ =
        ∑ p ∈ range (871*m-71), gateRun e M (S-2+p) 12 (ext ψ) := by
      unfold gateRun
      rw [← mul_sum]
      exact congrArg (fun y => gateScale e * y) (N_runs (by omega) ψ)
    rw [q] at h1
    have h2 := N.low he hC (n := M) (s := S) (nr := 871*m-71) (by omega) (by omega) (by omega) hφ
    rw [← E_ext (hg := by linarith)] at h2
    have h3 : dν * ∑ p ∈ range (871*m-71), ∑ x ∈ range (2^M), emp (S+p) 12 x * ext ψ x^2 + (c0+c1+c2+νq*(((871*m-71 : ℕ):ℝ)+((9:ℕ):ℝ))) * ∑ x ∈ range (2^M), ext ψ x^2 ≤
        ∑ x ∈ range (2^M), (800*2^j*(dν*conD s B j i x + νq + 71/800*(νq+dν)) + (c0+c1+c2+9*νq-71*(νq+dν))) * ext ψ x^2 := by
      rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_mul, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have o : ∑ p ∈ range (871*m-71), emp (S+p) 12 x ≤ 800*2^j*conD s B j i x + (71*m-71) := by
        rw [inner_gaps (fun p => emp (S+p) 12 x) (show 871 = 800+71 from rfl) h0]
        have o1 : ∑ t ∈ range m, ∑ q ∈ range 800, emp (S+(871*t+q)) 12 x ≤ 800*2^j*conD s B j i x := by
          rw [ce]
          have : ∑ t ∈ range m, blkD s B ((b0+t : ℕ):ℤ) x = (∑ t ∈ range m, ∑ q ∈ range 800, emp (S+(871*t+q)) 12 x)/800 := by
            rw [sum_div]; exact sum_congr rfl fun t ht => bl t (mem_range.1 ht) x
          rw [this]; field_simp; linarith
        have o2 : ∑ t ∈ range (m-1), ∑ q ∈ range 71, emp (S+(871*t+800+q)) 12 x ≤ 71*m-71 := by
          refine (sum_le_sum fun t _ => sum_le_sum fun q _ => emp1 _ _ _).trans ?_
          simp [Nat.cast_sub (show 1 ≤ m by omega)]
          linarith
        linarith
      have mr : (m:ℝ) ≤ 2^j := by exact_mod_cast hm2
      have := mul_le_mul_of_nonneg_left o hd
      have := mul_le_mul_of_nonneg_left mr hd
      have := mul_le_mul_of_nonneg_left mr hν
      rw [Nat.cast_sub (show 71 ≤ 871*m by omega)]
      push_cast
      linarith
    have q0 : (0:ℝ) ≤ 13/(800*2^j)^2 := by positivity
    refine h1.trans ?_
    have h4 : ∑ x : Fin (2^M), κκD νq dν (c0+c1+c2+9*νq-71*(νq+dν)) j (conD s B j i x) * ψ x^2 =
        13/(800*2^j)^2 * ∑ x ∈ range (2^M), (800*2^j*(dν*conD s B j i x + νq + 71/800*(νq+dν)) + (c0+c1+c2+9*νq-71*(νq+dν))) * ext ψ x^2 := by
      rw [sum_ext (fun x => κκD νq dν (c0+c1+c2+9*νq-71*(νq+dν)) j (conD s B j i x)), mul_sum]
      exact sum_congr rfl fun x _ => by rw [κκD]; ring
    rw [h4]
    have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ C * F.E ψ +
      ∑ x ∈ range (2^M), (800*2^j*(dν*conD s B j i x + νq + 71/800*(νq+dν)) + (c0+c1+c2+9*νq-71*(νq+dν))) * ext ψ x^2)) q0
    linarith
end noise

end
end Theory.KitaevCut.Window
