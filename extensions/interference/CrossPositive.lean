import CrossEnds

/-! # Positivity of three products of commuting projections -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


theorem proj_prod {U V : Register n} (hu : Uᴴ = U) (hv : Vᴴ = V)
    (hs : U*U = 1) (ht : V*V = 1) (hc : V*U = U*V) :
    0 ≤ (1+U)*(1+V) := by
  have h : (1+V)*(1+U) = (1+U)*(1+V) := by
    simp only [mul_add,add_mul,mul_one,one_mul,hc]
    abel
  have e (X : Register n) (hx : X*X = 1) :
      (1+X)*(1+X) = (2:ℝ) • (1+X) := by
    simp only [mul_add,add_mul,mul_one,one_mul,hx,two_smul]
    abel
  have k := congr_nonneg (show 0 ≤ (1 : Register n) from zero_le_one) ((1+U)*(1+V))
  rw [mul_one,conjTranspose_mul,conjTranspose_add,conjTranspose_add,conjTranspose_one,hu,hv,h,
    ← mul_assoc,mul_assoc (1+U) (1+V) (1+U),h,← mul_assoc,e U hs,
    smul_mul_assoc,smul_mul_assoc,mul_assoc,e V ht,mul_smul_comm,smul_smul] at k
  have t := smul_nonneg (show (0:ℝ) ≤ 1/4 by norm_num) k
  rwa [smul_smul,show (1/4:ℝ)*(2*2) = 1 by norm_num,one_smul] at t

theorem inside_positive {X : Register (n+1)} (h : 0 ≤ X) : 0 ≤ inside X := by
  have k : front 1 (back (0 : Register (n+1)) 1) = 0 := by
    ext
    simp [front_apply,back_apply]
  simpa only [inside,k] using front_mono (back_mono h)

theorem left_exterior (n : ℕ) :
    0 ≤ inside (1 + zR n) + front σz (back (1 + zR n) 1) := by
  let U := front σz (1 : Register (n+4))
  let V := inside (zR n)
  have u : Uᴴ = U := by unfold U;rw [front_star,sz_herm,conjTranspose_one]
  have v : Vᴴ = V := by unfold V inside;rw [front_star,back_star,z_star,conjTranspose_one]
  have s : U*U = 1 := by unfold U;rw [front_mul,sz_sq,one_mul,front_one]
  have t : V*V = 1 := by unfold V inside;rw [front_mul,back_mul,z_sq,one_mul,back_one,front_one]
  have c : V*U = U*V := by unfold V U inside;rw [front_mul,front_mul,one_mul,mul_one,one_mul,mul_one]
  convert proj_prod u v s t c using 1
  unfold V U inside
  simp only [add_mul,mul_add,one_mul,mul_one,back_add,back_one,front_add,front_one,
    front_mul]
  abel

theorem right_exterior (n : ℕ) :
    0 ≤ inside (1 + pairL (n+1)) +
      front 1 (back ((1 + pairL (n+1)) * lastFlip n) σx) := by
  let U := inside (pairL (n+1))
  let V := front 1 (back (lastFlip n) σx)
  have f : (lastFlip n)ᴴ = lastFlip n := by rw [lastFlip,back_star,conjTranspose_one,sx_herm]
  have g : lastFlip n * lastFlip n = 1 := by rw [lastFlip,back_mul,sx_sq,one_mul,back_one]
  have h : lastFlip n * pairL (n+1) = pairL (n+1) * lastFlip n := by
    rw [lastFlip,pair_left,back_mul,back_mul,one_mul,mul_one,one_mul,mul_one]
  have u : Uᴴ = U := by unfold U inside;rw [front_star,back_star,pair_star,conjTranspose_one]
  have v : Vᴴ = V := by unfold V;rw [front_star,back_star,f,conjTranspose_one,sx_herm]
  have s : U*U = 1 := by unfold U inside;rw [front_mul,back_mul,pair_sq,one_mul,back_one,front_one]
  have t : V*V = 1 := by unfold V;rw [front_mul,back_mul,g,sx_sq,one_mul,back_one,front_one]
  have c : V*U = U*V := by
    unfold V U inside
    simp only [front_mul,back_mul,h,one_mul,mul_one]
  convert proj_prod u v s t c using 1
  unfold V U inside
  simp only [add_mul,mul_add,one_mul,mul_one,back_add,back_one,front_add,front_one,
    front_mul,back_mul]

end
end Theory.KitaevBlock.Interference
