import ZoneDecide

set_option autoImplicit false
namespace Theory.KitaevCut.Zone
noncomputable section
open Finset
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

theorem table {N : ℕ} (hN : 0 < N) (pos : ∀ ψ, 0 ≤ F.E ψ) {l₁ l₂ r₁ r₂ : X → ℝ}
    (mem : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ x, 0 ≤ y x ∧ y x ≤ 1)
    {γL γR tL uL wL tR uR wR : ℝ} (γ0 : 0 ≤ γL) (γ1 : 0 ≤ γR) (hL : 0 < wL) (hR : 0 < wR)
    {kl kr : ℕ → ℕ → ℝ}
    (nl : F.Noise (F.chd (fun x => sn (clip (Tail.crd (uL-l₁ x) (tL-l₂ x) / wL)))
      (fun x => cs (clip (Tail.crd (uL-l₁ x) (tL-l₂ x) / wL))))
      (fun x => kl (cell N (l₁ x)) (cell N (l₂ x))) γL)
    (nr : F.Noise (F.chd (fun x => sn (clip (Tail.crd (r₂ x-uR) (r₁ x-tR) / wR)))
      (fun x => cs (clip (Tail.crd (r₂ x-uR) (r₁ x-tR) / wR))))
      (fun x => kr (cell N (r₁ x)) (cell N (r₂ x))) γR)
    {V W V' loL hiL loR hiR : ℕ → ℕ → ℝ}
    (hA : F.Low fun x => V (cell N (l₁ x)) (cell N (l₂ x)))
    (hC : F.Low fun x => V (cell N (r₁ x)) (cell N (r₂ x)))
    (hB : F.Low fun x => V (cell N (l₂ x)) (cell N (r₁ x)))
    (bl : ∀ p < N, ∀ s < N, loL p s ≤ angle wL (Tail.crd (uL-p/N) (tL-(s+1)/N)) ∧
      angle wL (Tail.crd (uL-(p+1)/N) (tL-s/N)) ≤ hiL p s)
    (br : ∀ p < N, ∀ s < N, loR p s ≤ angle wR (Tail.crd ((s+1)/N-uR) (p/N-tR)) ∧
      angle wR (Tail.crd (s/N-uR) ((p+1)/N-tR)) ≤ hiR p s)
    (cR : ∀ p < N, ∀ s < N, ∀ m < N, m = (p+s)/2 ∨ m = (p+s+1)/2 → ∀ q < N,
      W q m ≤ loR p s * V p s + (1-loR p s) * V q p - kr p s ∧
      W q m ≤ hiR p s * V p s + (1-hiR p s) * V q p - kr p s)
    (cL : ∀ p < N, ∀ s < N, ∀ m < N, m = (p+s)/2 ∨ m = (p+s+1)/2 → ∀ q < N,
      (1+γL) * (1+γR) * V' m q ≤ loL p s * V p s + (1-loL p s) * W s q -
        (1+γR) * (kl p s) ∧
      (1+γL) * (1+γR) * V' m q ≤ hiL p s * V p s + (1-hiL p s) * W s q -
        (1+γR) * (kl p s)) :
    F.Low fun x => V' (cell N ((l₁ x + l₂ x)/2)) (cell N ((r₁ x + r₂ x)/2)) := by
  intro ψ hψ
  have NR : (0:ℝ) < N := by exact_mod_cast hN
  have t := F.two pos (fun x => circle _) (fun x => sn_pos (clip_mem _)) (fun x => cs_pos (clip_mem _))
    (fun x => circle _) (fun x => sn_pos (clip_mem _)) (fun x => cs_pos (clip_mem _))
    γ1 nl nr hA hC hB hψ
  have G0 : 0 < (1+γL) * (1+γR) := by positivity
  refine le_of_mul_le_mul_left (le_trans ?_ t) G0
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have m1 := mem l₁ (by simp) x
  have m2 := mem l₂ (by simp) x
  have m3 := mem r₁ (by simp) x
  have m4 := mem r₂ (by simp) x
  have dn : ∀ y : ℝ, 0 ≤ y → (cell N y:ℝ)/N ≤ y := fun y h => by
    rw [div_le_iff₀ NR]; linarith [cell_le (N := N) h]
  have un : ∀ y : ℝ, y ≤ 1 → y ≤ ((cell N y:ℝ)+1)/N := fun y h => by
    rw [le_div_iff₀ NR]; linarith [le_cell hN h]
  have k1 := cell_lt hN (l₁ x)
  have k2 := cell_lt hN (l₂ x)
  have k3 := cell_lt hN (r₁ x)
  have k4 := cell_lt hN (r₂ x)
  have hm := cR _ k3 _ k4 _ (cell_lt hN ((r₁ x + r₂ x)/2)) (cell_mean hN m3.1 m3.2 m4.1 m4.2) _ k2
  have hv := cL _ k1 _ k2 _ (cell_lt hN ((l₁ x + l₂ x)/2)) (cell_mean hN m1.1 m1.2 m2.1 m2.2) _
    (cell_lt hN ((r₁ x + r₂ x)/2))
  have sL1 := (bl _ k1 _ k2).1.trans (angle_mono hL (crd_mono (o := uL - (cell N (l₁ x):ℝ)/N) (o' := uL - l₁ x)
    (i := tL - ((cell N (l₂ x):ℝ)+1)/N) (i' := tL - l₂ x) (by linarith [dn _ m1.1]) (by linarith [un _ m2.2])))
  have sL2 := (angle_mono hL (crd_mono (o := uL - l₁ x) (o' := uL - ((cell N (l₁ x):ℝ)+1)/N)
    (i := tL - l₂ x) (i' := tL - (cell N (l₂ x):ℝ)/N) (by linarith [un _ m1.2]) (by linarith [dn _ m2.1]))).trans
      (bl _ k1 _ k2).2
  have sR1 := (br _ k3 _ k4).1.trans (angle_mono hR (crd_mono (o := ((cell N (r₂ x):ℝ)+1)/N - uR) (o' := r₂ x - uR)
    (i := (cell N (r₁ x):ℝ)/N - tR) (i' := r₁ x - tR) (by linarith [un _ m4.2]) (by linarith [dn _ m3.1])))
  have sR2 := (angle_mono hR (crd_mono (o := r₂ x - uR) (o' := (cell N (r₂ x):ℝ)/N - uR)
    (i := r₁ x - tR) (i' := ((cell N (r₁ x):ℝ)+1)/N - tR) (by linarith [dn _ m4.1]) (by linarith [un _ m3.2]))).trans
      (br _ k3 _ k4).2
  have ce : ∀ u, cs u^2 = 1 - sn u^2 := fun u => by linarith [circle u]
  simp only [angle] at sL1 sL2 sR1 sR2
  rw [ce, ce]
  set A := sn (clip (Tail.crd (uL - l₁ x) (tL - l₂ x) / wL))^2 with hA'
  set B := sn (clip (Tail.crd (r₂ x - uR) (r₁ x - tR) / wR))^2 with hB'
  have A1 : A ≤ 1 := by
    have := circle (clip (Tail.crd (uL - l₁ x) (tL - l₂ x) / wL))
    nlinarith [sq_nonneg (cs (clip (Tail.crd (uL - l₁ x) (tL - l₂ x) / wL)))]
  have w1 := between sR1 sR2 (add_le_of_le_sub_right hm.1) (add_le_of_le_sub_right hm.2)
  have v3 := between sL1 sL2 (add_le_of_le_sub_right hv.1) (add_le_of_le_sub_right hv.2)
  have := mul_le_mul_of_nonneg_left (le_sub_right_of_add_le w1) (by linarith : 0 ≤ 1-A)
  linarith

end
end Theory.KitaevCut.Zone
