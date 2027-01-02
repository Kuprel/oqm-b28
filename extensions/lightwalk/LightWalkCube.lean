import LightWalkWalk

/-! Estimating the hypercube adjacency form with a bound on the set sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def cost (r : ℝ) (S : Mask n) (v : Site n) := if v ∈ S then 1/r else r

theorem swap_cost (hr : 0 < r) (S : Mask n) (v : Site n) (x y : ℝ) :
    2 * x * y ≤ cost r S v * x^2 + cost r (swapBit S v) v * y^2 := by
  by_cases h : v ∈ S
  · simp only [cost,h,swapBit,ite_true,Finset.notMem_erase,ite_false]
    field_simp
    nlinarith only [sq_nonneg (x-r*y)]
  · simp only [cost,h,swapBit,ite_false,Finset.mem_insert_self,ite_true]
    field_simp
    nlinarith only [sq_nonneg (y-r*x)]

theorem cost_sum (hr : 0 < r) (S : Mask n) :
    ∑ v, cost r S (v+1) ≤ ((n+3:ℕ):ℝ)*r+S.card/r := by
  have he : (∑ v, cost r S (v+1)) = ∑ v, cost r S v :=
    Equiv.sum_comp (Equiv.addRight 1) (cost r S)
  rw [he]
  calc
    _ ≤ ∑ v : Site n, (r + if v ∈ S then 1/r else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      unfold cost
      split <;> linarith
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_ite_mem _ S (fun _ => 1/r)]
      simp only [Finset.univ_inter,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

def size (f : Mask n → ℝ) := ∑ S, f S ^ 2

def light (r : ℝ) (f : Mask n → ℝ) : Prop := ∀ S, f S ≠ 0 → (S.card : ℝ) ≤ r^2*(n+3:ℕ)

theorem cube_sum (hr : 0 < r) (f : Mask n → ℝ) (hf : light r f) :
    ∑ S, ∑ v, cost r S (v+1) * f S ^ 2 ≤ 2*(n+3:ℕ)*r * size f := by
  rw [size,Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← Finset.sum_mul]
  by_cases he : f S = 0
  · simp [he]
  refine mul_le_mul_of_nonneg_right ((cost_sum hr S).trans ?_) (sq_nonneg _)
  have h1 := (div_le_iff₀ hr).mpr (show (S.card:ℝ) ≤ (n+3:ℕ)*r*r by
    nlinarith only [hf S he])
  linarith

theorem swap_pair (hr : 0 < r) (f g : Mask n → ℝ) (v : Site n) :
    ∑ S, 2 * f S * g (swapBit S v) ≤
    ∑ S, (cost r S v * f S ^ 2 + cost r S v * g S ^ 2) := by
  let G := fun S : Mask n => cost r S v * g S ^ 2
  have he : (∑ S, G (swapBit S v)) = ∑ S, G S :=
    Equiv.sum_comp ((swap_twice v).toPerm _) G
  rw [Finset.sum_add_distrib,← he,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ => swap_cost hr S v _ _

end
end Theory.KitaevPauli.Ring.LightWalk
