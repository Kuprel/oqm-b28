import FieldRight

/-! Express the cost of the suffix in the basis of its first bit. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Field
open Finset Matrix
noncomputable section

theorem suffix_cost {e : ℝ} (he : 0 < e) (a m : ℕ) (φ : ℕ → ℝ)
    (w : ℕ → Cube m → ℝ) (hw : ∀ u, ∀ y < 2^m, w u (wd m y) = φ (u+2^(a+1)*y)) :
    ∑ u ∈ range (2^(a+1)), q (extra (D e m) (T m) (sgnb u a)) (w u) =
      ∑ x ∈ range (2^(a+1+m)), φ x^2 +
        ∑ k ∈ range (a+1+m-a), hh (1+e) (a+1+m) (a+(k+1)) φ := by
  let v := fun u => Sum.elim (w u) (w (2^a+u))
  have hv : ∀ u < 2^a, ∀ y < 2^(m+1), v u (wd (m+1) y) = φ (u+2^a*y) := by
    intro u _ y hy
    have t : y/2 < 2^m := by rw [pow_succ] at hy; omega
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · rw [show y = 0 + 2*(y/2) by omega, wd_0]
      change w u (wd m (y/2)) = _
      rw [hw _ _ t,pow_succ]; ring_nf
    · rw [show y = 1 + 2*(y/2) by omega, wd_1]
      change w (2^a+u) (wd m (y/2)) = _
      rw [hw _ _ t,pow_succ]; ring_nf
  have f1 : ∀ u < 2^a, q (P e 0 (D e m) (T m)) (v u) = ∑ y ∈ range (2^(m+1)), φ (u+2^a*y)^2 +
      ∑ k ∈ range (m+1), hh (1+e) (m+1) (k+1) (fun y => φ (u+2^a*y)) := by
    intro u hu
    have p1 := q_P (site he m) 1 (v u)
    have p0 := q_P (site he m) 0 (v u)
    have c : q (P e 1 (D e m) (T m)) (v u) = En (1+e) (m+1) fun y => φ (u+2^a*y) := by
      refine (q_chain he (m+1) (v u)).trans ?_
      have : ∀ ψ : ℕ → ℝ, (∀ y < 2^(m+1), ψ y = φ (u+2^a*y)) → En (1+e) (m+1) ψ = En (1+e) (m+1) fun y => φ (u+2^a*y) := by
        intro ψ hψ
        rw [En, En]; congr 1
        · exact sum_congr rfl fun y hy => by rw [hψ y (mem_range.1 hy)]
        · refine sum_congr rfl fun k _ => sum_congr rfl fun y hy => ?_
          rw [hψ y (mem_range.1 hy), hψ _ (Nat.xor_lt_two_pow (mem_range.1 hy) (msk_lt _ _))]
      exact this _ fun y hy => hv u hu y hy
    have h0 : hh (1+e) (m+1) 0 (fun y => φ (u+2^a*y)) = e^2 * (v u ⬝ᵥ v u) -
        2*e * (v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v u)) := by
      have j : v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v u) =
          ∑ y ∈ range (2^(m+1)), φ (u+2^a*y) * φ (u+2^a*(y ^^^ msk (m+1) 0)) := by
        rw [dot_wd']
        refine sum_congr rfl fun y hy => ?_
        rw [J_wd' m _ (mem_range.1 hy), hv u hu y (mem_range.1 hy), hv u hu _ (Nat.xor_lt_two_pow (mem_range.1 hy) (msk_lt _ _))]
      have d : v u ⬝ᵥ v u = ∑ y ∈ range (2^(m+1)), φ (u+2^a*y)^2 :=
        (dot_wd' m (v u) (v u)).trans (sum_congr rfl fun y hy => by rw [hv u hu y (mem_range.1 hy), pow_two])
      rw [j, d, hh, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [sl, ite_eq_left rfl]; ring
    have tt : v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v u) =
        2 * ((v u ∘ Sum.inl) ⬝ᵥ (T m *ᵥ (v u ∘ Sum.inr))) := by
      rw [fromBlocks_mulVec, dot_sum]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero]
      rw [symm_dot (site he m).tsym (v u ∘ Sum.inr) (v u ∘ Sum.inl), dotProduct_comm (T m *ᵥ (v u ∘ Sum.inr))]; ring
    have E : En (1+e) (m+1) (fun y => φ (u+2^a*y)) = ∑ y ∈ range (2^(m+1)), φ (u+2^a*y)^2 +
        (∑ k ∈ range (m+1), hh (1+e) (m+1) (k+1) (fun y => φ (u+2^a*y)) + hh (1+e) (m+1) 0 (fun y => φ (u+2^a*y))) := by
      rw [En, sum_range_succ' _ (m+1)]
    rw [c, E, h0, tt] at p1
    rw [p0]; linarith
  have g2 : ∑ k ∈ range (a+(m+1)-a), hh (1+e) (a+(m+1)) (a+(k+1)) φ =
      ∑ u ∈ range (2^a), ∑ k ∈ range (m+1), hh (1+e) (m+1) (k+1) (fun y => φ (u+2^a*y)) := by
    rw [show a+(m+1)-a = m+1 by omega, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have := hh_split (g := 1+e) (n := a+(m+1)) (p := a) (k := k+1) (by omega) φ (fun h => absurd h (Nat.succ_ne_zero k))
    rwa [show a+(m+1)-a = m+1 by omega] at this
  have br : ∀ u < 2^a, sgnb (2^a+u) a = -1 := by
    intro u hu
    have k := Nat.testBit_two_pow_mul_add 1 hu a
    simp only [mul_one, lt_self_iff_false, ↓reduceIte, Nat.sub_self] at k
    rw [sgnb, k]
    rfl
  rw [show a+1+m = a+(m+1) by omega, split_pow a (m+1) fun x => φ x^2, g2,
    ← sum_add_distrib, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have t : sgnb u a = 1 := by rw [sgnb,Nat.testBit_lt_two_pow (mem_range.1 hu)];rfl
  rw [← f1 u (mem_range.1 hu), t, br _ (mem_range.1 hu), split_q]
  rfl

end
end Theory.KitaevCut.Window.Field
