import MeshGate
import Kitaev.Cut.Tab

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Zone.Mesh
open Finset hiding val
open Pack
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- The cut energy is nonnegative. Enlarging the common denominator
therefore preserves the estimate, even when some table entries are negative. -/
theorem increase (pos : ∀ ψ, 0 ≤ F.E ψ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : X → ℝ} (h : F.Low (fun x => V x / a)) : F.Low (fun x => V x / b) := by
  intro ψ hψ
  have z (c : ℝ) : (∑ x, V x / c * ψ x ^ 2) = (∑ x, V x * ψ x ^ 2) / c := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have k := h ψ hψ
  rw [z] at k ⊢
  exact (div_le_iff₀ (ha.trans_le hab)).mpr (((div_le_iff₀ ha).mp k).trans
    (mul_le_mul_of_nonneg_left hab (pos ψ)))

theorem shrink {T a b t u v : ℝ} (hT : 0 < T) (h : t ≤ a*u + (1-a)*v - b) :
    t/T ≤ a*(u/T) + (1-a)*(v/T) - b/T := by
  rw [div_le_iff₀ hT]
  field_simp
  linarith only [h]

theorem shrink2 {T a b t u v c d : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : t ≤ a*u + (1-a)*v - b) :
    (1+c)*(1+d)*(t/(T*(1+c)*(1+d))) ≤
      a*(u/T) + (1-a)*(v/T) - (1+d)*(b/(T*(1+d))) := by
  have l : 0 < 1+c := by positivity
  have r : 0 < 1+d := by positivity
  field_simp
  linarith only [h]

/-- One level of the recursion. `VC`, `WC` are columns, `WR`, `VR` are rows. -/
theorem level {T₀ T₁ : ℝ} (hT : 0 < T₀) (pos : ∀ ψ, 0 ≤ F.E ψ) {l₁ l₂ r₁ r₂ : X → ℝ}
    (mem : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ x, 0 ≤ y x ∧ y x ≤ 1)
    (dl : ∀ k x, l₁ x = l₁ (F.σ k x) ∨ l₂ x = l₂ (F.σ k x))
    (dr : ∀ k x, r₂ x = r₂ (F.σ k x) ∨ r₁ x = r₁ (F.σ k x)) {K0 K1 γ : ℝ}
    {TL SL WL TR SR WR' A D a0 a1 a2 a3 b0 b1 b2 b3 : ℕ} (γ0 : 0 ≤ γ) (hL : 0 < WL) (hR : 0 < WR')
    (hD : 0 < D) (k0 : 0 ≤ K0) (k1 : 0 ≤ K1)
    (hd : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ k x, |y x - y (F.σ k x)| ≤ 2 * (A/3200 : ℝ))
    (hn : ∀ y ∈ [l₁, l₂, r₁, r₂], F.Noise (F.var y) (fun x => K0 + K1 * cell 800 (y x)) γ)
    {VC WR WC VR : Code}
    (vV : ∀ s < 800, Row 800 (VC s)) (vR : ∀ s < 800, Row 800 (WR s)) (vC : ∀ s < 800, Row 800 (WC s))
    (vV' : ∀ s < 800, Row 800 (VR s))
    (tW : ∀ p < 800, ∀ s < 800, turn WR WC p s = true)
    (hr : ∀ p < 800, ∀ s < 800, sideR (pk (fun _ => 1) 800) (pk (fun _ => 2^31) 800) TR SR WR' A D a0 a1 a2 a3 VC WC p s = true)
    (hl : ∀ p < 800, ∀ s < 800, sideL (pk (fun _ => 1) 800) (pk (fun _ => 2^31) 800) TL SL WL A D b0 b1 b2 b3 VC WR VR p s = true)
    (payR : Paid K0 K1 γ (T₀*q WR') 0 D a0 a1 a2 a3)
    (payL : Paid K0 K1 γ (T₀*(1+extra γ D WR')*q WL) 0 D b0 b1 b2 b3)
    (next : T₀*(1+extra γ D WL)*(1+extra γ D WR') ≤ T₁)
    (hA : F.Low fun x => val (dig (VC (cell 800 (l₂ x))) (cell 800 (l₁ x)))/T₀)
    (hC : F.Low fun x => val (dig (VC (cell 800 (r₂ x))) (cell 800 (r₁ x)))/T₀)
    (hB : F.Low fun x => val (dig (VC (cell 800 (r₁ x))) (cell 800 (l₂ x)))/T₀) :
    F.Low fun x => val (dig (VR (cell 800 ((l₁ x + l₂ x)/2))) (cell 800 ((r₁ x + r₂ x)/2)))/T₁ := by
  have WLp : (0:ℝ) < WL := by exact_mod_cast hL
  have WRp : (0:ℝ) < WR' := by exact_mod_cast hR
  have nL := on_left F (S := SL) (T := TL) hT pos γ0 k0 k1 hL hD dl (mem _ (by simp)) (mem _ (by simp))
    (hd _ (by simp)) (hd _ (by simp)) (hn _ (by simp)) (hn _ (by simp)) payL
  have nR := on_right F (S := SR) (T := TR) hT pos γ0 k0 k1 hR hD dr (mem _ (by simp)) (mem _ (by simp))
    (hd _ (by simp)) (hd _ (by simp)) (hn _ (by simp)) (hn _ (by simp)) payR
  have a := extra0 γ0 D WL
  have b := extra0 γ0 D WR'
  apply increase F pos (by positivity) next
  refine table F (N := 800) (by decide) pos mem
    (uL := ((SL:ℝ)-TL)/1600) (uR := ((SR:ℝ)-TR)/1600)
    (tL := (TL:ℝ)/1600) (wL := (WL:ℝ)/3200) (tR := (TR:ℝ)/1600) (wR := (WR':ℝ)/3200)
    (kl := fun p s => ((zleft SL A D b0 b1 b2 b3 p s:ℝ)/131072) / (T₀*(1+extra γ D WR')))
    (kr := fun p s => (zright SR A D a0 a1 a2 a3 p s:ℝ)/131072/T₀)
    (extra0 γ0 D WL) (extra0 γ0 D WR') (by positivity) (by positivity) nL nR
    (V := fun p s => val (dig (VC s) p) / T₀)
    (W := fun q m => val (dig (WC m) q) / T₀)
    (V' := fun m q => val (dig (VR m) q) / (T₀*(1+extra γ D WL)*(1+extra γ D WR')))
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
    exact ⟨shrink hT h1,shrink hT h2⟩
  · intro p hp s hs m hm hk q hq
    have z := cond_split (hl p hp s hs)
    have cl : zleft SL A D b0 b1 b2 b3 p s < 2^17 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true z.1)
    have t := pair_sound z.2 hm hk
    have h1 := ineq_real (l := down WL (zLlo TL SL WL p s)) (down_le' hL (top_le _ _)) (ineq_sound (vV' m hm) (vR s hs) ((vV s hs).2 p hp) cl
      (down_le' hL (top_le _ _)) t.1 q hq)
    have h2 := ineq_real (up_le _ _) (ineq_sound (vV' m hm) (vR s hs) ((vV s hs).2 p hp) cl (up_le _ _) t.2 q hq)
    have w : dig (WR s) q = dig (WC q) s := Nat.eq_of_beq_eq_true (tW s hs q hq)
    rw [w] at h1 h2
    exact ⟨shrink2 hT a b h1,shrink2 hT a b h2⟩

end
end Theory.KitaevCut.Zone.Mesh
