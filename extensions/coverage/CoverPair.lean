import CoverRemove

/-!
# A lower comparison that persists through a step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def fraction (m : ℕ) : ℝ := m / ((m:ℝ)+4)
def Follows (X : Mat n) (p : ℝ) (v : Vec n) :=
  ∀ u, Cone u → p*(u ⬝ᵥ v) ≤ u ⬝ᵥ (X *ᵥ v)

variable {P Q X A : Mat n} {u v : Vec n}

theorem fraction_bounds (m : ℕ) : 0 ≤ fraction m ∧ fraction m ≤ 1 := by
  unfold fraction
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem discount (hP : Budget P m) (hQ : Budget Q 1) (hu : Cone u) (hv : Cone v) :
    fraction m * (u ⬝ᵥ ((P+Q) *ᵥ v)) ≤ u ⬝ᵥ (P *ᵥ v) := by
  rw [fraction,add_mulVec,dotProduct_add,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (hQ.high hu hv) (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [h,hP.low hu hv]

theorem Follows.plus (hv : Follows X p v) (hu : Follows X p u) : Follows X p (v+u) := by
  intro x hx
  rw [mulVec_add,dotProduct_add,dotProduct_add,mul_add]
  exact add_le_add (hv _ hx) (hu _ hx)

theorem Follows.weaken (hv : Follows X p v) (h : q ≤ p) (hc : Cone v) :
    Follows X q v := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right h (hx.2.dot hc.2)).trans (hv _ hx)

theorem Follows.step (hv : Follows X p v) (hp : 0 ≤ p) (hc : Cone v)
    (ha : Removal A X m) (hx : Positive X) : Follows X (p*fraction m) (A *ᵥ v) := by
  obtain ⟨P,Q,rfl,hP,hQ,he⟩ := ha
  intro x h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (discount hP hQ h hc) hp).trans ?_
  rw [symm_dot hP.ok.sym]
  refine (hv _ (hP.ok.cone h)).trans ?_
  rw [← symm_dot hP.ok.sym,add_mulVec,mulVec_add,dotProduct_add,mulVec_mulVec,
    mulVec_mulVec,he]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i)
    (hx.vector (hQ.ok.pos.vector hc.1) i)

end
end Theory.KitaevCut.Cover
