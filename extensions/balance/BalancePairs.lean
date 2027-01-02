import BalanceHeld
import BalanceRows

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Count.Balance
open Finset hiding val ext
open Window Pack
noncomputable section

section
variable {s B M : ℕ} {e t : ℝ} {he : 0 < e}
  (HW : HeldW e (energyAt t) first (costAt t) (shiftAt t)) (HN : HeldN e he t)

include HW HN in
theorem pairs (t0 : 0 ≤ t) (t1 : t ≤ 1) (start : (1:ℝ)-fraction ≤ t)
    (hs : 59 ≤ s) (hs' : s ≤ 929) (hB : 1 ≤ B) (hM : s+871*B+16 = M)
    {VC U T R : Code} {A : ℕ → Code} {v1 v3 : ℕ}
    (hv1 : (initial:ℝ)/800 ≤ (v1:ℝ)/2^40)
    (hv3 : (v3:ℝ)/2^40 ≤ (initial:ℝ)*(799/800) - first)
    (hr : ∀ i < 801, valid U T R i = true)
    (knots : ∀ i < 801, ∀ j < 9, knotOK U T A i j = true)
    (ht : ∀ i < 801, ∀ q < 800, cellOK VC A i q = true)
    (h00 : dig (VC 0) 0 ≤ 65536) (h99 : dig (VC 799) 799 ≤ 65536)
    (h1 : ∀ q < 800, (dig (VC q) 799)*8388608 + q*v1 ≤ v3 + 65536*8388608) (k : ℤ) :
    (chain (1+e) (by linarith) M).Low fun x => val (dig (VC (cell 800 (blkD s B (k+1) x))) (cell 800 (blkD s B k x))) := by
  intro ψ hψ
  have hE : (0:ℝ) ≤ initial := by exact_mod_cast (show 0 ≤ initial by decide +kernel)
  have hd := shift0 t0 t1
  have E0 : 0 ≤ (chain (1+e) (by linarith) M).E ψ := chain_pos he ψ
  have cell1 : cell 800 1 = 799 := by norm_num [cell]
  have cell0 : cell 800 0 = 0 := by simp [cell]
  have neg : ∀ {t : ℕ}, t ≤ 65536 → val t ≤ 0 := fun {t} h => by
    have : (t:ℝ) ≤ 65536 := by exact_mod_cast h
    rw [val]; linarith
  rcases lt_or_ge k 0 with hk | hk
  · have bk : ∀ x, blkD s B k x = 1 := fun x => by rw [blkD, ite_eq_left hk]
    rcases lt_or_ge (k+1) 0 with hk1 | hk1
    · refine le_trans (sum_nonpos fun x _ => ?_) E0
      beta_reduce
      rw [bk, show blkD s B (k+1) x = 1 by rw [blkD, ite_eq_left hk1], cell1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg h99) (sq_nonneg _)
    · have := HW.first hs hs' hB hM (ext ψ)
      rw [E_ext]
      refine le_trans ?_ this
      rw [← sum_ext (fun x => energyAt t*(1 - blkD s B 0 x) - first)]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      beta_reduce
      rw [bk, cell1, show k+1 = 0 by omega]
      have m := blk_memD (s := s) (B := B) 0 x
      have q1 := le_cell (N := 800) (by norm_num) m.2
      have q2 := h1 _ (cell_lt (N := 800) (by norm_num) (blkD s B 0 x))
      set z := blkD s B 0 x
      set q := cell 800 z
      have q2 : ((dig (VC q) 799 : ℕ):ℝ)*8388608 + q*v1 ≤ v3 + 65536*8388608 := by exact_mod_cast q2
      push_cast at q1
      have q0 := mul_le_mul_of_nonneg_right (initial_le start) (sub_nonneg.mpr m.2)
      have q3 := mul_le_mul_of_nonneg_left q1 hE
      have q4 := mul_le_mul_of_nonneg_right hv1 (Nat.cast_nonneg (α := ℝ) q)
      rw [val]
      have : (((dig (VC q) 799 : ℕ):ℝ) - 65536)/131072 = (((dig (VC q) 799 : ℕ):ℝ)*8388608 - 65536*8388608)/2^40 := by ring
      rw [this]
      have : (((dig (VC q) 799 : ℕ):ℝ)*8388608 - 65536*8388608)/2^40 ≤ (v3:ℝ)/2^40 - q*v1/2^40 := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  rcases lt_or_ge k B with hk2 | hk2
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hb : b < B := by exact_mod_cast hk2
    choose m hm eq using fun x : Fin (2^M) => count_existsD (s := s) hb x
    have cnt (x : Fin (2^M)) :
        ∑ i : Fin 800, emp (s+871*b+i) 12 (x:ℕ) = m x := by
      have t := eq x
      rw [blk_natD hb, ← Fin.sum_univ_eq_sum_range (fun j => emp (s+871*b+j) 12 (x:ℕ))] at t
      linarith
    have base := (chain (1+e) (by linarith) M).paid_cut (CreditSpec.weights (S := weights U T R) hr)
      (V := fun x => energyAt t*(1 - blkD s B ((b+1 : ℕ):ℤ) x) - costAt t)
      (κ := fun x => 800*(nuq t + dnu t*blkD s B b x) + cQ t)
      (κ₁ := fun x => 800*(nuq₁ t + dnu₁ t*blkD s B b x) + cQ₁ t)
      (D := Dual.debit e s b M)
      CQ0 hd (chain_pos he)
      (A := fun i x => emp (s+871*b+i) 12 x) (fun i x => emp01 _ _ _)
      (m := m) (fun x => Nat.le_of_lt_succ (hm x)) cnt
      (fun i _ => by rfl)
      (fun i φ hφ h0 => by
        rw [E_ext]
        refine le_trans (le_of_eq ?_) (HW.cut (by omega) hM hb i.2 (φ := ext φ) fun x hx => ?_)
        · rw [← sum_ext (fun x => energyAt t*(1 - blkD s B ((b+1 : ℕ):ℤ) x) - costAt t - shiftAt t*(800-(((i:ℕ):ℝ)+1)))]
          refine congrArg₂ (· + ·) ?_ rfl
          exact sum_congr rfl fun x _ => by push_cast; ring
        · rw [ext]; split_ifs with hx'
          · exact h0 ⟨x, hx'⟩ hx
          · rfl)
      (by exact HN.nB (by omega) hM hb)
      (by exact HN.extra (by omega) hM hb)
      (fun k x => by push_cast; exact blk_fewD (s := s) (by omega) b M k x)
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (base ψ hψ)
    have right := right_grid (s := s) (B := B) (b := b+1) (x:ℕ)
    push_cast at right
    have val0 := bound knots ht t0 t1 start (hm x) right
    beta_reduce
    rw [eq x, show ((b+1 : ℕ):ℤ) = (b:ℤ)+1 by push_cast; rfl]
    push_cast
    exact val0
  · refine le_trans (sum_nonpos fun x _ => ?_) E0
    beta_reduce
    rw [show blkD s B k x = 0 by rw [blkD, ite_eq_right (by omega), ite_eq_right (by omega)], show blkD s B (k+1) x = 0 by rw [blkD, ite_eq_right (by omega), ite_eq_right (by omega)], cell0]
    exact mul_nonpos_of_nonpos_of_nonneg (neg h00) (sq_nonneg _)
end
end
end Theory.KitaevCut.Count.Balance
