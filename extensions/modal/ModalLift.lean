import ModalPrevious

/-!
# A uniform relative gap on indices slightly to the right of a mode
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

def steep (n k l : ℕ) (δ : ℝ) : Prop :=
  (1+δ)*((2*k-l:ℕ):ℝ)*count n k l < ((l:ℝ)+1)*count n k (l+1)

theorem steep_of_mean (hl : l < k) (hd : 0 < δ)
    (hh : barrier k l + δ*k < extrasMean n k l) : steep n k l δ := by
  have he : barrier k l ≥ 0 := div_nonneg (by positivity) (denom hl).le
  have hx : copiesMean n k l ≤ k := by
    have h0 : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    unfold extrasMean at hh
    linarith only [hh,he,h0,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k)]
  rw [steep,← not_le,← share_iff n hl]
  unfold extrasMean at hh
  unfold share
  linarith only [hh,mul_le_mul_of_nonneg_left hx hd.le]

theorem after (P : Peak n (j+1) x) (hx : x ∈ Ioc (0:ℝ) (1/12)) (hd : 0 < δ)
    (hw : 1 < δ*(steps n:ℝ)) (hv : 2*x+40*δ = w)
    (hi : ((j+1:ℕ):ℝ) ∈ Ioo ((w-δ)*steps n) ((w+δ)*steps n))
    (hg : w+4*δ < 1/5)
    (hl : (l:ℝ) ∈ Icc ((w+2*δ)*steps n) ((w+4*δ)*steps n)) :
    steep n (steps n) l δ := by
  have hp : 0 < (steps n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 9) (steps_ge n))
  rw [Nat.cast_add,Nat.cast_one] at hi
  have ht : (j:ℝ) ≤ l := by linarith only [hi.2,hl.1,hw]
  have ht' : j ≤ l := by exact_mod_cast ht
  have hu : 3*(l:ℝ) ≤ steps n := by linarith only [hl.2,mul_lt_mul_of_pos_right hg hp,hp]
  have hu' : 3*l ≤ steps n := by exact_mod_cast hu
  have hk := steps_ge n
  have he : 0 ≤ (j:ℝ)+1-(2*steps n+1)*x := by
    linarith only [hi.1,congrArg (·*(steps n:ℝ)) hv,hw,hx.2]
  have hm := P.excess hx (by omega) he
  have h1 := barrier_inc ht' hu' hk
  have h2 := extra_mono n ht' (show l < steps n by omega)
  apply steep_of_mean (by omega) hd
  linarith only [hm,h1,h2,hw,hi.1,hl.2,hx.2,congrArg (·*(steps n:ℝ)) hv]

end
end Theory.KitaevPauli.Ring.Modal
