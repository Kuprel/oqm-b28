import PairDecayRate

/-!
# Separating new marks from older ones over a finite block
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {U V : Matrix ι ι ℂ} {u : ι → ℝ} {x y : ι → ℂ}
    {A B R M L δ f g : ℝ} {l : ℕ} {o : ι}

variable {v w : ℕ → ι → ℂ}

theorem remainder (h : Controls P U) (hp : P *ᵥ u = u) (hV : Controls P V)
    (hu : ∀ i, 0 < u i) (hw : ∀ k, w (k+1) = U *ᵥ w k + V *ᵥ v k)
    (hd : ∀ k, Dom u (A*r^k) (v k)) (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1) (k l : ℕ) :
    Dom u ((l:ℝ) * (A*r^k)) (w (k+l) - U^l *ᵥ w k) := by
  induction l with
  | zero => intro i; simp
  | succ l ih =>
    have hj := stable hV hp (hd (k+l))
    have he := dom_mono hu hj (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr' (Nat.le_add_right k l)) hA)
    have hf := dom_add (stable h hp ih) he
    rw [mulVec_sub,mulVec_mulVec,← pow_succ',sub_add_eq_add_sub,← hw] at hf
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact hf

theorem add_cost (h : Controls P U) (hp : P *ᵥ u = u) (hV : Controls P V)
    (hu : ∀ i, 0 < u i) (hv : ∀ k, v (k+1) = U *ᵥ v k)
    (hw : ∀ k, w (k+1) = U *ᵥ w k + V *ᵥ v k)
    (hd : ∀ k, Dom u (A*r^k) (v k)) (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1)
    (k l : ℕ) (he : Area u B (U^l *ᵥ v k) (U^l *ᵥ w k)) :
    Area u (B + (2*A^2*l)*r^k) (v (k+l)) (w (k+l)) := by
  have hj := dom_mono hu (hd (k+l)) (mul_le_of_le_one_right hA
    (pow_le_one₀ hr.le hr'))
  have hz := area_pair hj (remainder h hp hV hu hw hd hA hr hr' k l)
  rw [← powers hv] at he
  have hf := area_add he hz
  rw [add_sub_cancel] at hf
  convert hf using 1
  ring

theorem small_cost (h : Controls P U) (hp : P *ᵥ u = u) (hV : Controls P V)
    (hu : ∀ i, 0 < u i) (hv : ∀ k, v (k+1) = U *ᵥ v k)
    (hw : ∀ k, w (k+1) = U *ᵥ w k + V *ᵥ v k) (hw0 : w 0 = 0)
    (hd : ∀ k, Dom u (A*r^k) (v k)) (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1) (k : ℕ) :
    Area u (2*A^2*k) (v k) (w k) := by
  have hz : Area u 0 (U^k *ᵥ v 0) (U^k *ᵥ w 0) := by
    intro i j
    simp [cross,hw0]
  simpa using add_cost h hp hV hu hv hw hd hA hr hr' 0 k hz

end
end Theory.KitaevCut.PairDecay
