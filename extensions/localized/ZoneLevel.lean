import ZoneGate
import Kitaev.Cut.Tab

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Theory.KitaevCut.Zone
open Finset hiding val
open Pack
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- One level of the recursion. `VC`, `WC` are columns, `WR`, `VR` are rows. -/
theorem level (pos : ∀ ψ, 0 ≤ F.E ψ) {l₁ l₂ r₁ r₂ : X → ℝ}
    (mem : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ x, 0 ≤ y x ∧ y x ≤ 1)
    (dl : ∀ k x, l₁ x = l₁ (F.σ k x) ∨ l₂ x = l₂ (F.σ k x))
    (dr : ∀ k x, r₂ x = r₂ (F.σ k x) ∨ r₁ x = r₁ (F.σ k x)) {K0 K1 γ : ℝ}
    {TL SL WL TR SR WR' A D a0 a1 a2 a3 b0 b1 b2 b3 : ℕ} (γ0 : 0 ≤ γ) (hL : 0 < WL) (hR : 0 < WR')
    (hD : 0 < D) (k0 : 0 ≤ K0) (k1 : 0 ≤ K1)
    (hd : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ k x, |y x - y (F.σ k x)| ≤ 2 * (A/800 : ℝ))
    (hn : ∀ y ∈ [l₁, l₂, r₁, r₂], F.Noise (F.var y) (fun x => K0 + K1 * cell 200 (y x)) γ)
    {VC WR WC VR : Code}
    (vV : ∀ s < 200, Row 200 (VC s)) (vR : ∀ s < 200, Row 200 (WR s)) (vC : ∀ s < 200, Row 200 (WC s))
    (vV' : ∀ s < 200, Row 200 (VR s)) (cap : ∀ m < 200, ∀ q < 200, dig (VR m) q ≤ 78643)
    (tW : ∀ p < 200, ∀ s < 200, turn WR WC p s = true)
    (hr : ∀ p < 200, ∀ s < 200, sideR (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TR SR WR' A D a0 a1 a2 a3 VC WC p s = true)
    (hl : ∀ p < 200, ∀ s < 200, sideL (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TL SL WL A D b0 b1 b2 b3 VC WR VR p s = true)
    (payR : Paid K0 K1 γ (q WR') 0 D a0 a1 a2 a3)
    (payL : Paid K0 K1 γ ((1+extra γ D WR')*q WL) (reserve γ D WL WR') D b0 b1 b2 b3)
    (hA : F.Low fun x => val (dig (VC (cell 200 (l₂ x))) (cell 200 (l₁ x))))
    (hC : F.Low fun x => val (dig (VC (cell 200 (r₂ x))) (cell 200 (r₁ x))))
    (hB : F.Low fun x => val (dig (VC (cell 200 (r₁ x))) (cell 200 (l₂ x)))) :
    F.Low fun x => val (dig (VR (cell 200 ((l₁ x + l₂ x)/2))) (cell 200 ((r₁ x + r₂ x)/2))) := by
  have WLp : (0:ℝ) < WL := by exact_mod_cast hL
  have WRp : (0:ℝ) < WR' := by exact_mod_cast hR
  have nL := on_left F (S := SL) (T := TL) pos γ0 k0 k1 hL hD dl (mem _ (by simp)) (mem _ (by simp))
    (hd _ (by simp)) (hd _ (by simp)) (hn _ (by simp)) (hn _ (by simp)) payL
  have nR := on_right F (S := SR) (T := TR) pos γ0 k0 k1 hR hD dr (mem _ (by simp)) (mem _ (by simp))
    (hd _ (by simp)) (hd _ (by simp)) (hn _ (by simp)) (hn _ (by simp)) payR
  refine table F (N := 200) (by decide) pos mem
    (uL := ((SL:ℝ)-TL)/400) (uR := ((SR:ℝ)-TR)/400)
    (tL := (TL:ℝ)/400) (wL := (WL:ℝ)/800) (tR := (TR:ℝ)/400) (wR := (WR':ℝ)/800)
    (kl := fun p s => ((zleft SL A D b0 b1 b2 b3 p s:ℝ)/131072 - reserve γ D WL WR') / (1+extra γ D WR'))
    (kr := fun p s => (zright SR A D a0 a1 a2 a3 p s:ℝ)/131072)
    (extra0 γ0 D WL) (extra0 γ0 D WR') (by positivity) (by positivity) nL nR
    (V := fun p s => val (dig (VC s) p)) (W := fun q m => val (dig (WC m) q)) (V' := fun m q => val (dig (VR m) q))
    (loL := fun p s => (down WL (zLlo TL SL WL p s) : ℝ)/4096) (hiL := fun p s => (up WL (zLhi TL SL WL p s) : ℝ)/4096)
    (loR := fun p s => (down WR' (zRlo TR SR WR' p s) : ℝ)/4096) (hiR := fun p s => (up WR' (zRhi TR SR WR' p s) : ℝ)/4096)
    hA hC hB (fun p _ s _ => by exact_mod_cast angle_L (T := TL) (S := SL) hL p s) (fun p _ s _ => by exact_mod_cast angle_R (T := TR) (S := SR) hR p s) ?_ ?_
  · intro p hp s hs m hm hk q hq
    have w := cond_split (hr p hp s hs)
    have cl : zright SR A D a0 a1 a2 a3 p s < 2^17 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true w.1)
    have t := pair_sound w.2 hm hk
    have h1 := ineq_real (l := down WR' (zRlo TR SR WR' p s)) (down_le' hR (top_le _ _)) (ineq_sound (vC m hm) (vV p hp) ((vV s hs).2 p hp) cl
      (down_le' hR (top_le _ _)) t.1 q hq)
    have h2 := ineq_real (up_le _ _) (ineq_sound (vC m hm) (vV p hp) ((vV s hs).2 p hp) cl (up_le _ _) t.2 q hq)
    exact ⟨h1,h2⟩
  · intro p hp s hs m hm hk q hq
    have z := cond_split (hl p hp s hs)
    have cl : zleft SL A D b0 b1 b2 b3 p s < 2^17 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true z.1)
    have t := pair_sound z.2 hm hk
    have h1 := ineq_real (l := down WL (zLlo TL SL WL p s)) (down_le' hL (top_le _ _)) (ineq_sound (vV' m hm) (vR s hs) ((vV s hs).2 p hp) cl
      (down_le' hL (top_le _ _)) t.1 q hq)
    have h2 := ineq_real (up_le _ _) (ineq_sound (vV' m hm) (vR s hs) ((vV s hs).2 p hp) cl (up_le _ _) t.2 q hq)
    have w : dig (WR s) q = dig (WC q) s := Nat.eq_of_beq_eq_true (tW s hs q hq)
    rw [w] at h1 h2
    have a := extra0 γ0 D WL
    have b := extra0 γ0 D WR'
    have G1 : 1 ≤ (1+extra γ D WL) * (1+extra γ D WR') :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have v3 : val (dig (VR m) q) ≤ 0.1 := by
      have : (dig (VR m) q : ℝ) ≤ 78643 := by exact_mod_cast cap m hm q hq
      rw [val, div_le_iff₀ (by norm_num)]; linarith
    have g := mul_le_mul_of_nonneg_left v3 (sub_nonneg.2 G1)
    have bp : 0 < 1+extra γ D WR' := by positivity
    have eq : (1+extra γ D WR') * (((zleft SL A D b0 b1 b2 b3 p s : ℝ)/131072 -
        reserve γ D WL WR') / (1+extra γ D WR')) =
        (zleft SL A D b0 b1 b2 b3 p s : ℝ)/131072 - reserve γ D WL WR' :=
      mul_div_cancel₀ _ bp.ne'
    rw [eq, reserve]
    constructor <;> linarith

end
end Theory.KitaevCut.Zone
