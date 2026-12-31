import DuoColors

/-!
# The two-color balance over the natural numbers
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem paint_plug (x y : ℝ) (A B : Two) (i j : Fin 2) (w v : Two) :
    let s := (plug x y A + plug x y B)/2
    let r := (plug x y A - plug x y B)/2
    plug x y (paint A B i j w v) =
      (idle s i * plug x y w + jump s i * plug x y v) + r*(z j*plug x y v) := by
  simp only [paint,idle,jump,z]
  split_ifs <;> simp only [map_add,map_mul,map_one] <;> ring

theorem build_plug (x y : ℝ) (A B : Two) (g : Config n → ℕ) (k : ℕ) (w : Config n) :
    plug x y (build A B g k w) =
      iterate (plug x y A) (plug x y B) (fun u => (g u:ℝ)) k w := by
  induction k generalizing w with
  | zero => simp [build,iterate]
  | succ k ih =>
    rw [build,map_sum,iterate,forward,Pi.add_apply,kernel_row,Pi.smul_apply,smul_eq_mul,
      current,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [paint_plug,ih,ih]

theorem color_plug (x y : ℝ) (n k : ℕ) : plug x y (color n k) = sumFree x y n k := by
  simp only [color,map_sum,build_plug,plug_X,plug_CX,Nat.cast_one,sumFree,free]

theorem ends_plug (x y : ℝ) (n k : ℕ) : plug x y (ends n k) = pinned y x n k := by
  have e : (fun u => (targets n u:ℝ)) = singles n := by
    funext w
    simp [targets,singles]
  simp only [ends,map_sum,build_plug,plug_X,plug_CX,pinned,e]

theorem balance_colors (n k : ℕ) :
    ((n+3 : ℕ):Two) * (1+X) * (1+C X) * color n k =
      color n (k+1) + ((2^(n+2) : ℕ):Two) * (X * C X * ends n k) := by
  apply plug_ext
  intro x y hx hy
  simp only [map_natCast,map_one,map_add,map_mul,plug_X,plug_CX,color_plug,
    ends_plug,map_pow,map_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  exact two_balance hx hy n k

theorem color_zero (n : ℕ) : color n 0 = ((2^(n+2) : ℕ) : Two) := by
  simp [color,build,states]

end
end Theory.KitaevPauli.Ring.Duo
