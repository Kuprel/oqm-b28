import CubicTest

/-!
# Third moment of the potential in the ground measure
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def quotient (t : ℝ) (n : ℕ) (i : Cube (n+1)) := potential t n i / u t n i

theorem quotient_nonneg (ht : 0 < t) (n : ℕ) : 0 ≤ quotient t n :=
  fun i => div_nonneg (potential_pos ht n i) (u_pos ht n i)

theorem quotient_eq (ht : 0 < t) (n : ℕ) :
    layer (u t n) (quotient t n) 1 = potential t n := by
  funext i
  rw [layer,pow_one,quotient,mul_div_cancel₀]
  exact (arm_positive ht (ground ht n) i).ne'

theorem square_eq (v f : Cube n → ℝ) :
    layer v f 2 ⬝ᵥ v = layer v f 1 ⬝ᵥ layer v f 1 := by
  apply Finset.sum_congr rfl
  intro i _
  unfold layer
  ring

theorem norm_sq (ht : 1/8 ≤ t) (n : ℕ) :
    potential t n ⬝ᵥ potential t n ≤ 16/25 := by
  have p : 0 < t := by linarith
  have e := solve_bound (stronger_low p le_rfl n) (by linarith) (u t n)
  rw [stronger,zero_smul,sub_zero,sub_zero,(ground p n).unit] at e
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4)
    (show (5:ℝ)/4 ≤ 1+2*t-0 by linarith) 2
  have h := mul_le_mul_of_nonneg_right a (dotProduct_nonneg_of_nonneg (potential_pos p n) (potential_pos p n))
  unfold potential at h ⊢
  linarith only [h,e]

theorem moment (ht : 1/8 ≤ t) (n : ℕ) :
    layer (u t n) (quotient t n) 3 ⬝ᵥ u t n ≤ 256/75 := by
  have p : 0 < t := by linarith
  have h := lower ht (quotient_nonneg p n)
  rw [quotient_eq p,potential_eq p,square_eq,quotient_eq p] at h
  linarith only [h,norm_sq ht n]

end
end Theory.KitaevCut.Cubic
