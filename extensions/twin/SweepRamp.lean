import SweepWindow

/-! The two linear pieces may use any admissible end contribution. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
structure EndRamp (h K kc a b : ℕ) (e E d0 c : ℝ) (dr : ℕ → ℝ) where
  S : ℕ → Mat
  Λ : ℕ → Mat
  P : ℕ → ℕ → Mat
  R : ℕ → ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  sΛ : ∀ q, EndBound h (Λ q)
  P0 : ∀ q, P q K = fun _ _ => 0
  R0 : ∀ q, R q K = fun _ _ => 0
  L0 : CL K = fun _ _ => 0
  C0 : CR K = fun _ _ => 0
  flatB : Psd (h+2) fun x y => bond (1+e) h x y + d0 * one x y + lft (S 0) x y - rgt (h+1) (S 0) x y - P 0 0 x y - R 0 0 x y
  flatL : ∀ k < K, Psd (h+1+k+2) fun x y => rgt (h+1+k+1) (P 0 k) x y + lft (R 0 k) x y - P 0 (k+1) x y - R 0 (k+1) x y
  segB : ∀ s < 2, ∀ σ < 2, Psd (h+2) fun x y =>
    (1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b)) * bond (1+e) h x y +
    1/((a:ℝ)+b) * (Λ (s+σ) x y) +
    ((if σ = 0 then d0 else dr s) - (1+E)/((a:ℝ)+b)) * one x y + lft (S (s+σ)) x y - rgt (h+1) (S (s+σ)) x y +
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+1) (S (s+1)) x y - rgt (h+1) (S s) x y) - P (s+σ) 0 x y - R (s+σ) 0 x y
  segL : ∀ s < 2, ∀ σ < 2, ∀ k < K, Psd (h+1+k+2) fun x y =>
    (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) + rgt (h+1+k+1) (P (s+σ) k) x y -
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+1+k+1) (P (s+1) k) x y - rgt (h+1+k+1) (P s k) x y) +
    lft (R (s+σ) k) x y - P (s+σ) (k+1) x y - R (s+σ) (k+1) x y
  left : Psd (h+1) fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S 0 x y - CL 0 x y
  levL : ∀ k < K, Psd (h+1+k+1) fun x y => rgt (h+1+k) (CL k) x y + R 0 k x y - CL (k+1) x y
  right : Psd (h+1) fun x y => c * one x y - S 2 x y - CR 0 x y
  levR : ∀ k < K, Psd (h+1+k+1) fun x y => lft (CR k) x y + P 2 k x y - CR (k+1) x y


variable {m₀ a b : ℕ}
namespace EndRamp
variable {h K kc : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}
open RampCert (weight)
def pay (C : EndRamp h K kc a b e E d0 c dr) (m₀ m : ℕ) : Mat := fun x y => if m ≤ m₀ then 0 else
  (1/((a:ℝ)+b) - ((m:ℝ)-m₀)/((a:ℝ)+b)) * bond (1+e) h x y +
    1/((a:ℝ)+b) * lin m₀ a b (fun q => C.Λ q x y) m +
    ((if m ≤ m₀+a then (1-((m:ℝ)-m₀)/a) * d0 + ((m:ℝ)-m₀)/a * dr 0 else (1-((m:ℝ)-m₀-a)/b) * d0 + ((m:ℝ)-m₀-a)/b * dr 1) -
      d0 - (1+E)/((a:ℝ)+b)) * one x y

theorem bot (C : EndRamp h K kc a b e E d0 c dr) (ha : 0 < a) (hb : 0 < b) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ m₀+a+b) :
    Psd (h+1+1) fun x y => (bond (1+e) h x y + d0 * one x y) + C.pay m₀ m x y + lft (fun x y => lin m₀ a b (fun q => C.S q x y) m) x y -
      rgt (h+1) (fun x y => lin m₀ a b (fun q => C.S q x y) (m-1)) x y - lin m₀ a b (fun q => C.P q 0 x y) m - lin m₀ a b (fun q => C.R q 0 x y) m := by
  have a0 : (a:ℝ) ≠ 0 := by positivity
  have b0 : (b:ℝ) ≠ 0 := by positivity
  have ab : (a:ℝ)+b ≠ 0 := by positivity
  rcases Nat.lt_or_ge m₀ m with c0 | c0
  · have cm : ((m-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub h1]; norm_num
    rcases Nat.lt_or_ge (m₀+a) m with c1 | c1
    · -- second piece
      obtain ⟨w0, w1⟩ := weight (m₀ := m₀+a) hb c1 (by omega)
      push_cast at w0 w1
      rw [← sub_sub] at w0 w1
      refine Psd_mix w0 w1 (C.segB 1 (by norm_num) 0 (by norm_num)) (C.segB 1 (by norm_num) 1 (by norm_num)) fun x y => ?_
      have eS : (fun x y => lin m₀ a b (fun q => C.S q x y) m) = fun x y => (1-((m:ℝ)-m₀-a)/b) * C.S 1 x y + ((m:ℝ)-m₀-a)/b * C.S 2 x y :=
        funext fun x => funext fun y => lin_2 c1.le ha
      have eS' : (fun x y => lin m₀ a b (fun q => C.S q x y) (m-1)) = fun x y => (1-(((m-1:ℕ):ℝ)-m₀-a)/b) * C.S 1 x y + (((m-1:ℕ):ℝ)-m₀-a)/b * C.S 2 x y :=
        funext fun x => funext fun y => lin_2 (by omega) ha
      rw [eS, eS', rgt_mix, lft_mix, lin_2 c1.le ha, lin_2 c1.le ha, pay, ite_eq_right (by omega), lin_2 c1.le ha, ite_eq_right (by omega), cm]
      norm_num
      field_simp
      ring
    · obtain ⟨w0, w1⟩ := weight ha c0 c1
      refine Psd_mix w0 w1 (C.segB 0 (by norm_num) 0 (by norm_num)) (C.segB 0 (by norm_num) 1 (by norm_num)) fun x y => ?_
      have eS : (fun x y => lin m₀ a b (fun q => C.S q x y) m) = fun x y => (1-((m:ℝ)-m₀)/a) * C.S 0 x y + ((m:ℝ)-m₀)/a * C.S 1 x y :=
        funext fun x => funext fun y => lin_1 c0.le c1 ha
      have eS' : (fun x y => lin m₀ a b (fun q => C.S q x y) (m-1)) = fun x y => (1-(((m-1:ℕ):ℝ)-m₀)/a) * C.S 0 x y + (((m-1:ℕ):ℝ)-m₀)/a * C.S 1 x y :=
        funext fun x => funext fun y => lin_1 (by omega) (by omega) ha
      rw [eS, eS', rgt_mix, lft_mix, lin_1 c0.le c1 ha, lin_1 c0.le c1 ha, pay, ite_eq_right (by omega), lin_1 c0.le c1 ha, ite_eq_left c1, cm]
      norm_num
      field_simp
      ring
  · refine Psd_congr' (C.flatB) fun x y => ?_
    have eS : ∀ m' ≤ m₀, (fun x y => lin m₀ a b (fun q => C.S q x y) m') = C.S 0 := fun m' h' => funext fun x => funext fun y => lin_0 h'
    rw [eS m c0, eS (m-1) (by omega), lin_0 c0, lin_0 c0, pay, ite_eq_left c0]
    ring

end EndRamp
end
end Theory.KitaevCut.Window
