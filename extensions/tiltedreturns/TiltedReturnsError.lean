import TiltedReturnsVisits

/-! Use the quadratic form gap between the first and the last marked steps. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem stretched (hb : Positive B) (hr : rows B d) (hc : rows Bᵀ d) (x y : Config n → ℝ)
    (t : ℝ) :
    2*t*(x ⬝ᵥ B *ᵥ y) ≤ d*(t^2*(x ⬝ᵥ x)+y ⬝ᵥ y) := by
  have h := form_bound hb hr hc (t • x) y
  rw [smul_dotProduct,smul_dotProduct,dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

theorem through (hk : 0 < k) (hb : Positive B) (hr : rows B d) (hc : rows Bᵀ d) (hd : 0 ≤ d)
    (x y : Config n → ℝ) (h : y ⬝ᵥ y ≤ 4*k*(y ⬝ᵥ B *ᵥ x)) :
    x ⬝ᵥ B *ᵥ (x+y) ≤ d*(2+4*k*d)*(x ⬝ᵥ x) := by
  let t := 1+4*k*d
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 ≤ y ⬝ᵥ B *ᵥ x := by
    exact nonneg_of_mul_nonneg_right ((norm_nn _).trans h) (by positivity)
  have hu : x ⬝ᵥ B *ᵥ y ≤ d*t*(x ⬝ᵥ x) := by
    have h1 := stretched hb hr hc x y t
    have h2 := stretched (B:=Bᵀ) (by intro u v;exact hb v u) hc
      (by rw [transpose_transpose];exact hr) x y t
    rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec] at h2
    apply le_of_mul_le_mul_left _ ht
    unfold t at *
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h hd,hn]
  rw [mulVec_add,dotProduct_add]
  unfold t at hu
  linarith only [hu,form_bound hb hr hc x x]

theorem block_error (hk : 0 < k) (ha : Positive A) (he : Aᵀ = A) (hb : Positive B)
    (hr : rows B d) (hc : rows Bᵀ d) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hf : ∀ y, y ⬝ᵥ (A+B) *ᵥ y ≤ (1-1/(4*(k:ℝ))) * (y ⬝ᵥ y)) :
    x ⬝ᵥ (block (A+B) k x - block A k x) ≤ d*(2+4*k*d)*(block A k x ⬝ᵥ block A k x) := by
  have hy := positive_vec hb (block_pos ha hx k)
  exact (sandwich ha he hb hx k).trans (through hk hb hr hc hd _ _
    (block_form hk (positive_add ha hb) hy hf))

end
end Theory.KitaevPauli.Ring.TiltedReturns
