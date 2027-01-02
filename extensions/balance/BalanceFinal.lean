import Kitaev.Cut.Roots
import DepthLevel
import ZoneMove
import MeshLevel
import BalancePairs
import BalanceTop
import Kitaev.Cut.Link

/-! Assembly at a coupling `e`: 20 levels of tables, the closed form above them, and all chain lengths. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Count.Balance
open Finset hiding val ext
open Window Pack
noncomputable section

/-- Noise constants of level `j`: `K0 + K1 * cell` and the coefficient of the energy. -/
def N0 (j : ℕ) : ℝ := 13/(800*2^j)^2*(800*2^j*((gdnu:ℝ)/800 + gnuq + 71/800*(gnuq+gdnu)) + ginnerCost)
def N1 (j : ℕ) : ℝ := 13/(800*2^j)^2*(800*2^j*((gdnu:ℝ)/800))
def Nγ (j : ℕ) : ℝ := 13/(800*2^j)^2*(gCQ:ℝ)

/-- Everything the kernel checks for one level. -/
structure Lev (j : ℕ) (VC WR WC VR VC' : Code) (TL SL WL TR SR WR' A D a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (T₀ T₁ : ℝ) : Prop where
  hT : 0 < T₀
  hD : 0 < D
  movement : 13/(800*2^j : ℝ) ≤ 2 * (A/3200 : ℝ)
  hL : 0 < WL
  hR : 0 < WR'
  vV : ∀ s < 800, Row 800 (VC s)
  vR : ∀ s < 800, Row 800 (WR s)
  vC : ∀ s < 800, Row 800 (WC s)
  vV' : ∀ s < 800, Row 800 (VR s)
  tW : ∀ p < 800, ∀ s < 800, turn WR WC p s = true
  tV : ∀ p < 800, ∀ s < 800, turn VR VC' p s = true
  hr : ∀ p < 800, ∀ s < 800, Zone.Mesh.sideR (pk (fun _ => 1) 800) (pk (fun _ => 2^31) 800) TR SR WR' A D a0 a1 a2 a3 VC WC p s = true
  hl : ∀ p < 800, ∀ s < 800, Zone.Mesh.sideL (pk (fun _ => 1) 800) (pk (fun _ => 2^31) 800) TL SL WL A D b0 b1 b2 b3 VC WR VR p s = true
  payR : Zone.Mesh.Paid (N0 j) (N1 j) (Nγ j) (T₀ * Zone.Mesh.q WR') 0 D a0 a1 a2 a3
  payL : Zone.Mesh.Paid (N0 j) (N1 j) (Nγ j)
    (T₀ * (1+Zone.Mesh.extra (Nγ j) D WR') * Zone.Mesh.q WL) 0 D b0 b1 b2 b3
  factor : T₀*(1+Zone.Mesh.extra (Nγ j) D WL)*(1+Zone.Mesh.extra (Nγ j) D WR') ≤ T₁

section
variable {s B M : ℕ} {e t : ℝ} {he : 0 < e} (HN : HeldN e he t)

/-- The table bound of level `j` for all neighbors. -/
def Tab (e : ℝ) (he : 0 < e) (s B M j : ℕ) (VC : Code) (T : ℝ) : Prop := ∀ k : ℤ,
  (chain (1+e) (by linarith) M).Low fun x => val (dig (VC (cell 800 (conD s B j (k+1) x))) (cell 800 (conD s B j k x))) / T

include HN in
theorem level_step (hs : 4 ≤ s) (hM : s+871*B+16 = M) {j : ℕ} {VC WR WC VR VC' : Code} {TL SL WL TR SR WR' A D a0 a1 a2 a3 b0 b1 b2 b3 : ℕ}
    {T₀ T₁ : ℝ} (L : Lev j VC WR WC VR VC' TL SL WL TR SR WR' A D a0 a1 a2 a3 b0 b1 b2 b3 T₀ T₁) (h : Tab e he s B M j VC T₀) : Tab e he s B M (j+1) VC' T₁ := by
  intro k
  have nn : ∀ m : ℤ, (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x => conD s B j m x)
      (fun x => N0 j + N1 j * cell 800 (conD s B j m x)) (Nγ j) := fun m φ hφ => by
    have := HN.gate.nC hs hM j m φ hφ
    refine this.trans (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have c := le_cell (N := 800) (by norm_num) (con_memD (s := s) (B := B) j m x).2
    push_cast at c
    simp only [κκD, N0, N1]
    have d := mul_le_mul_of_nonneg_left c gdnu0
    have p : (0:ℝ) ≤ 13/(800*2^j)^2*(800*2^j) := by positivity
    have := mul_le_mul_of_nonneg_left (show (gdnu:ℝ)*conD s B j m x ≤ gdnu/800 + gdnu/800*cell 800 (conD s B j m x) by linarith) p
    linarith
  have ng0 : 0 ≤ N0 j := by
    have := ginnerCost0
    have ν := gnuq0
    have δ := gdnu0
    unfold N0
    positivity
  have ng1 : 0 ≤ N1 j := by
    have := gdnu0
    unfold N1
    positivity
  have r := Zone.Mesh.level (chain (1+e) (by linarith) M) L.hT (chain_pos he)
    (l₁ := fun x => conD s B j (2*k) x) (l₂ := fun x => conD s B j (2*k+1) x) (r₁ := fun x => conD s B j (2*k+2) x) (r₂ := fun x => conD s B j (2*k+3) x)
    (fun y hy x => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact con_memD _ _ _)
    (fun i x => two_conD (by omega) M i j (by omega) x) (fun i x => two_conD (by omega) M i j (by omega) x)
    (K0 := N0 j) (K1 := N1 j) (γ := Nγ j) (mul_nonneg (by positivity) gCQ0) L.hL L.hR L.hD ng0 ng1
    (fun y hy u x => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        exact (con_move (by omega) M u j _ x).trans L.movement)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact nn _)
    L.vV L.vR L.vC L.vV' L.tW L.hr L.hl L.payR L.payL L.factor
    (h (2*k)) (by have := h (2*k+2); rwa [show 2*k+2+1 = 2*k+3 by ring] at this) (by have := h (2*k+1); rwa [show 2*k+1+1 = 2*k+2 by ring] at this)
  intro ψ hψ
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (r ψ hψ)
  beta_reduce
  have eL : conD s B (j+1) k x = (conD s B j (2*k) x + conD s B j (2*k+1) x)/2 := rfl
  have eR : conD s B (j+1) (k+1) x = (conD s B j (2*k+2) x + conD s B j (2*k+3) x)/2 := by
    show (conD s B j (2*(k+1)) x + conD s B j (2*(k+1)+1) x)/2 = _
    rw [show 2*(k+1) = 2*k+2 by ring, show 2*k+2+1 = 2*k+3 by ring]
  rw [eL, eR]
  have t : dig (VR (cell 800 ((conD s B j (2*k) x + conD s B j (2*k+1) x)/2))) (cell 800 ((conD s B j (2*k+2) x + conD s B j (2*k+3) x)/2)) =
      dig (VC' (cell 800 ((conD s B j (2*k+2) x + conD s B j (2*k+3) x)/2))) (cell 800 ((conD s B j (2*k) x + conD s B j (2*k+1) x)/2)) :=
    Nat.eq_of_beq_eq_true (L.tV _ (cell_lt (by norm_num) _) _ (cell_lt (by norm_num) _))
  rw [t]
end

/-- The last table lies above the closed form `c - 4 φ(3/10 - L) - 4 φ(R - 3/10)`, `c = m / 2^17`. -/
def fitOK (VC : Code) (m p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.add (Nat.mul m 100665719) (Nat.mul 65536 100000000)) 160000)
    (Nat.add (Nat.mul (dig (VC q) p) 16000000000000)
      (Nat.mul 13194457120768 (Nat.add (Nat.mul (Nat.sub 239 p) (Nat.sub 239 p))
        (Nat.mul (Nat.sub q 240) (Nat.sub q 240)))))

theorem fit_sound {VC : Code} {m p q : ℕ} (h : fitOK VC m p q = true) {L R : ℝ}
    (hL : 800*L ≤ p+1) (hR : (q:ℝ) ≤ 800*R) :
    (m:ℝ)/131072 - 4*(Tail.φ (3/10 - L) + Tail.φ (R - 3/10)) ≤ val (dig (VC q) p) / (100665719/100000000) := by
  have h : (m*100665719+65536*100000000)*160000 ≤ dig (VC q) p*16000000000000 +
      13194457120768*((239-p)*(239-p) + (q-240)*(q-240)) := Nat.le_of_ble_eq_true h
  have h : ((m:ℝ)*100665719+65536*100000000)*160000 ≤ (dig (VC q) p:ℝ)*16000000000000 +
      13194457120768*(((239-p : ℕ):ℝ)*((239-p : ℕ):ℝ) +
      ((q-240 : ℕ):ℝ)*((q-240 : ℕ):ℝ)) := by exact_mod_cast h
  have a : ((239-p : ℕ):ℝ)^2/640000 ≤ Tail.φ (3/10 - L) := by
    rcases Nat.lt_or_ge p 239 with c | c
    · have : ((239-p : ℕ):ℝ) = 239-p := by rw [Nat.cast_sub (by omega)]; norm_num
      have p0 : (0:ℝ) ≤ ((239-p : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Tail.φ_pos (by linarith)]
      have := pow_le_pow_left₀ (show 0 ≤ ((239-p : ℕ):ℝ)/800 by positivity) (show ((239-p : ℕ):ℝ)/800 ≤ 3/10 - L by linarith) 2
      refine le_trans (le_of_eq ?_) this; ring
    · rw [show 239-p = 0 by omega]; simpa using Tail.φ_nonneg _
  have b : ((q-240 : ℕ):ℝ)^2/640000 ≤ Tail.φ (R - 3/10) := by
    rcases Nat.lt_or_ge 240 q with c | c
    · have : ((q-240 : ℕ):ℝ) = q-240 := by rw [Nat.cast_sub (by omega)]; norm_num
      have p0 : (0:ℝ) ≤ ((q-240 : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Tail.φ_pos (by linarith)]
      have := pow_le_pow_left₀ (show 0 ≤ ((q-240 : ℕ):ℝ)/800 by positivity) (show ((q-240 : ℕ):ℝ)/800 ≤ R - 3/10 by linarith) 2
      refine le_trans (le_of_eq ?_) this; ring
    · rw [show q-240 = 0 by omega]; simpa using Tail.φ_nonneg _
  rw [val]
  linarith

/-- **The square of the signed charge is at least `1/12000` at every size**, from what the certificates
give and the tables. -/
theorem chain_lower {e E w₁ w₂ d0 t : ℝ} (he : 0 < e) (h1 : e ≤ 101/1000) (HW : HeldW e E w₁ w₂ d0) (HN : HeldN e he t)
    {V0 V8 : Code} (base : ∀ s B M : ℕ, 59 ≤ s → s ≤ 929 → 1 ≤ B → s+871*B+16 = M → Tab e he s B M 0 V0 1)
    (up : ∀ s B M : ℕ, 4 ≤ s → s+871*B+16 = M → Tab e he s B M 0 V0 1 → Tab e he s B M 20 V8 (100665719/100000000))
    {m : ℕ} (hm : 66 ≤ m) (hm' : m ≤ 4000) (fit : ∀ p < 800, ∀ q < 800, fitOK V8 m p q = true)
    (n : ℕ) (v : Cube n → ℝ) : 1/12000 * (v ⬝ᵥ v) ≤ KitaevCut.q (D e n) v := by
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · have few : (n:ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg v)) (short_lower he n v)
    nlinarith [mul_le_mul_of_nonneg_right few he.le, mul_le_mul_of_nonneg_left
      (show (1:ℝ)-6*e ≤ 1-((n:ℝ)+1)*e by nlinarith) (show 0 ≤ 1-e by linarith)]
  refine low_of_chain he (fun ψ hψ => ?_) v
  rcases Nat.lt_or_ge 1000 n with h7 | h7
  · obtain ⟨B, s, hs, hs', hB, hM⟩ : ∃ B s : ℕ, 59 ≤ s ∧ s ≤ 929 ∧ 1 ≤ B ∧ s+871*B+16 = n := ⟨(n-75)/871, n-16-871*((n-75)/871), by omega, by omega, by omega, by omega⟩
    have T := up s B n (by omega) hM (base s B n hs hs' hB hM)
    have m0 : (66:ℝ) ≤ m := by exact_mod_cast hm
    have m1 : (m:ℝ) ≤ 4000 := by exact_mod_cast hm'
    have pi2 : Real.pi^2 ≤ 9.8697 := by
      have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
      refine this.trans (by norm_num)
    have K8 : κκD gnuq gdnu ginnerCost 20 1 ≤ 1/355000000 := by
      rw [κκD]; simp only [gnuq, gdnu, ginnerCost, gcQ, gc12]; norm_num
    have K8' : 0 ≤ κκD (gnuq:ℝ) gdnu ginnerCost 20 1 := by
      have := gnuq0; have := gdnu0; have := ginnerCost0; rw [κκD]; positivity
    have C8 : 13/(800*2^20)^2*(gCQ:ℝ)*((m:ℝ)/131072) ≤ 1/10000000000000000 := by
      have : 13/(800*2^20)^2*(gCQ:ℝ) ≤ 1/1000000000000000 := by simp only [gCQ]; norm_num
      have := mul_le_mul this (show (m:ℝ)/131072 ≤ 4000/131072 by linarith) (by positivity) (by norm_num)
      refine this.trans (by norm_num)
    have C8' : 0 ≤ 13/(800*2^20)^2*(gCQ:ℝ)*((m:ℝ)/131072) := by have := gCQ0; positivity
    have t := tail (s := s) (B := B) (M := n) he gCQ0 gnuq0 gdnu0 ginnerCost0 (fun j i => HN.gate.nC (by omega) hM j i) (by omega)
      (c := (m:ℝ)/131072) (μ := 4) (t := 3/10) (om := 1/12000) (a := 1/9600) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
        have h1 : 4*(Real.pi^2/64*(1/12000)) ≤ 4*(9.8697/64*(1/12000)) := by linarith
        have h2 : 5/2*(Real.pi^2/(16*(1/12000)))*(κκD gnuq gdnu ginnerCost 20 1 + 13/(800*2^20)^2*(gCQ:ℝ)*((m:ℝ)/131072)) ≤
            5/2*(9.8697/(16*(1/12000)))*(1/355000000+1/10000000000000000) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right pi2 (by norm_num)) (by norm_num)) (add_le_add K8 C8) (add_nonneg K8' C8') (by norm_num)
        refine (add_le_add h1 h2).trans (by norm_num))
      (fun k φ hφ => by
        refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (T k φ hφ)
        have a := con_memD (s := s) (B := B) 20 k x
        have b := con_memD (s := s) (B := B) 20 (k+1) x
        have a1 := le_cell (N := 800) (by norm_num) a.2
        have b1 := cell_le (N := 800) b.1
        push_cast at a1 b1
        exact fit_sound (fit _ (cell_lt (by norm_num) _) _ (cell_lt (by norm_num) _)) a1 b1)
    have r := top (by linarith) (by norm_num) (by norm_num) (by norm_num) t ψ hψ
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
    linarith
  · have := HW.short h6 h7 (ext ψ)
    rw [E_ext, sum_ext']
    exact this

end
end Theory.KitaevCut.Count.Balance
