import TrailPotential

/-!
# Weighted quadratic estimates for a masked vector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem comparison (ha : α ∈ Ioo (0:ℝ) (1/2)) {g : Vec n} (hg : ∀ i, 0 < g i)
    (w d : Vec n) (hd : ∀ i, w i ≠ 0 → Hit.step α g i ≤ d i * g i) :
    w ⬝ᵥ Hit.step α w ≤ ∑ i, d i * (w i*w i) := by
  let P := Kmat α n
  let f := fun i j => w i^2 * P i j * g j / g i
  have hf : ∑ i, ∑ j, f i j ≤ ∑ i, d i * (w i*w i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [f, mul_assoc,← Finset.sum_div,← Finset.mul_sum]
    change w i^2 * (P *ᵥ g) i / g i ≤ _
    by_cases hi : w i = 0
    · simp [hi]
    rw [div_le_iff₀ (hg _),K_step]
    apply le_trans (mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg _))
    exact le_of_eq (by ring)
  have hpair (i j : Config n) : 2 * (w i * (P i j * w j)) ≤ f i j + f j i := by
    have hr : P j i = P i j := congrFun (congrFun (K_symm α n) i) j
    unfold f
    rw [hr]
    have hi := hg i
    have hj := hg j
    field_simp
    have hn : 0 ≤ P i j := K_nn ha _ _ _
    nlinarith only [mul_nonneg hn (sq_nonneg (w i*g j - w j*g i))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => f j i)] at h
  change 2*(w ⬝ᵥ (Kmat α n *ᵥ w)) ≤ _ at h
  rw [K_step] at h
  linarith only [h,hf]

theorem split_sum {w : Vec n} (hw : mask w = w) (c d y : ℝ) :
    (∑ i, (if singles n i = 1 then d else y) *
      ((c • singles n + w) i * (c • singles n + w) i)) =
    d * c^2 * ((n+3:ℕ):ℝ) + y * (w ⬝ᵥ w) := by
  have he (i : Config n) :
      (if singles n i = 1 then d else y) *
        ((c • singles n + w) i * (c • singles n + w) i) =
        d*c^2*singles n i + y*(w i*w i) := by
    rcases single_cases i with ⟨j,rfl⟩|hi
    · have hh := congrFun hw (point j)
      rw [mask_point] at hh
      simp [← hh,single_point,sq]
    simp [hi]
  have h : ∑ i, singles n i = ((n+3:ℕ):ℝ) := by
    simpa [dotProduct] using singles_dot (n := n) (fun _ => 1)
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,h,dotProduct]

end
end Theory.KitaevPauli.Ring.Trail
