import InsetSlotGrid
import InsetCrossSign

/-!
# A symmetric crossing with no error on even inputs

Use the true crossing for an even input, and its transpose in the
opposite block. The two prescriptions agree where they overlap.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {σ : I → ℝ} {τ : J → ℝ}
    {T : Joint I J}

open Classical in
def finishCross (σ : I → ℝ) (τ : J → ℝ) (D : Joint I J) : Joint I J :=
  Matrix.of fun x y => if σ y.1*τ y.2 = 1 then D x y else
    if σ x.1*τ x.2 = 1 then D y x else 0

omit [Fintype I] [Fintype J] in
theorem finishCross_entry (T : Joint I J) (x y : I × J) (hy : σ y.1 * τ y.2 = 1) :
    finishCross σ τ T x y = T x y := by simp [finishCross,hy]

omit [Fintype I] [Fintype J] in
theorem finishCross_switch (h : switch σ τ T) : switch σ τ (finishCross σ τ T) := by
  intro x y hn
  simp only [finishCross,of_apply] at hn
  split at hn
  · exact h x y hn
  · split at hn
    · linarith only [h y x hn]
    · exact (hn rfl).elim

omit [Fintype I] [Fintype J] in
theorem finishCross_sym (h : switch σ τ T) : (finishCross σ τ T)ᵀ = finishCross σ τ T := by
  have hz (x y : I × J) (hx : σ x.1*τ x.2 = 1) (hy : σ y.1*τ y.2 = 1) : T x y = 0 := by
    by_contra hn
    have he := h x y hn
    rw [hy,one_mul,hx] at he
    norm_num at he
  ext x y
  by_cases hx : σ x.1*τ x.2 = 1
  · by_cases hy : σ y.1*τ y.2 = 1
    · rw [transpose_apply,finishCross_entry _ _ _ hx,finishCross_entry _ _ _ hy,hz y x hy hx,
        hz x y hx hy]
    · simp [finishCross,hx,hy]
  · by_cases hy : σ y.1*τ y.2 = 1 <;> simp [finishCross,hx,hy]

theorem finishCross_effect (T : Joint I J) {X : Matrix I J ℝ} (h : Sector σ τ 1 X) :
    effect (finishCross σ τ T) X = effect T X := by
  ext i j
  simp only [effect,of_apply]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))
  by_cases hn : X k l = 0
  · simp [hn]
  · rw [finishCross_entry T _ (k,l) (h k l hn)]

variable [DecidableEq I] [DecidableEq J] {a : Basis I} {b : Basis J}

theorem finiteCross_effect (L : Joint I J) {Y : Matrix I I ℝ} {U : Matrix J J ℝ}
    (hy : Yᵀ = Y) (hu : Uᵀ = U) (X : Matrix I J ℝ) :
    effect (finiteCross L Y U) X = effect (L-1) (Y * X) * U := by
  ext i j
  have eqY (k l : I) : Y k l = Y l k := congrArg (fun M : Matrix I I ℝ => M l k) hy
  have eqU (k l : J) : U k l = U l k := congrArg (fun M : Matrix J J ℝ => M l k) hu
  simp only [effect,finiteCross,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  let F (k : I) (l : J) (u : I) (v : J) :=
    Y k u * U j v * (L-1) (i,v) (u,l) * X k l
  have he := Finset.sum_comm (s := univ) (t := univ)
    (f := fun x y : I × J => F x.1 x.2 y.1 y.2)
  simp only [Fintype.sum_prod_type,F] at he
  rw [he,Finset.sum_comm]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun u _ => ?_))
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun l _ => sum_congr rfl (fun k _ => ?_))
  rw [eqY k u,eqU j v]
  ring

theorem even_effect (ha : a.Stable) (hb : b.Stable)
    {Y : Matrix I I ℝ} {U : Matrix J J ℝ} (hy : Yᵀ = Y) (hu : Uᵀ = U)
    {X : Matrix I J ℝ} (h : Sector a.tag b.tag 1 X) :
    effect (finishCross a.tag b.tag (crossing a b Y U)) X =
      effect (mixedInverse a b - 1) (Y * X) * U := by
  rw [finishCross_effect _ h,crossing_entry ha hb (mixed_resolves ha hb),finiteCross_effect _ hy hu]

end
end Theory.KitaevCut.Inset.Ends.Line
