import CutBitsEval

/-!
# The packed signed charge
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def signedPerm (s n j k X : ℕ) : ℤ :=
  let Y := perm s n k X
  (Y : ℤ) - 2 * ↑(Y &&& odd s n j)

theorem ev_term (hs : 0 < s) (hj : j ≤ n) (hk : k ≤ n) (hx : X < 2^(s*2^n)) :
    ev s (term (raw s n X) j k) = signedPerm s n j k X := by
  let Y := perm s n k X
  have hy := perm_lt hs hx k
  have g : term (raw s n X) j k =
      (fun x => raw s n Y x - 2 * raw s n (Y &&& odd s n j) x) := by
    funext x
    simp only [term,sign,Y,raw,dig_and,dig_perm hs hk,dig_odd hs hj]
    cases par n j x <;> simp [dig_ones];ring
  rw [g,ev_sub,ev_mul,ev_raw hy,ev_raw (lt_of_le_of_lt Nat.and_le_left hy)]
  rfl

noncomputable def rows (s n X : ℕ) (p L : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => rows s n X p L j + (p * signedPerm s n j j X +
      L * (signedPerm s n (j+1) (j+1) X - signedPerm s n j (j+1) X))

theorem ev_rows (hs : 0 < s) (hj : j ≤ n) (hx : X < 2^(s*2^n)) (p L : ℤ) :
    ev s (fun x => ∑ b ∈ range j, row p L (raw s n X) b x) = rows s n X p L j := by
  induction j with
  | zero => simp [ev,rows]
  | succ j ih =>
    simp only [sum_range_succ]
    have h : j ≤ n := by omega
    rw [ev_add,ih h]
    unfold row
    rw [ev_add,ev_mul,ev_mul,ev_sub,ev_term hs h h hx,ev_term hs hj hj hx,
      ev_term hs h hj hx,rows]

def charge (s n X : ℕ) (p L : ℤ) : ℤ :=
  rows s n X p L n + (p-L) * signedPerm s n n n X

theorem ev_mix (hs : 0 < s) (hx : X < 2^(s*2^n)) (p L : ℤ) :
    ev s (mix p L (raw s n X)) = charge s n X p L := by
  have eq : mix p L (raw s n X) = (fun x =>
      (∑ j ∈ range n, row p L (raw s n X) j x) + (p-L) * term (raw s n X) n n x) :=
    funext (mix_sum _ _ _)
  rw [eq,ev_add,ev_mul,ev_rows hs le_rfl hx,ev_term hs le_rfl le_rfl hx,charge]

theorem mix_sub (p L : ℤ) (v w : Cube n → ℤ) :
    mix p L (fun x => v x - w x) = fun x => mix p L v x - mix p L w x := by
  funext x
  apply Int.cast_injective (α := ℝ)
  have hv : vec (fun x => v x - w x) = vec v - vec w := by
    funext i; simp [PackedCut.vec]
  rw [Int.cast_sub,cast_mix,cast_mix,cast_mix,hv]
  simp only [scaled,mulVec_sub,smul_sub,Pi.add_apply,Pi.sub_apply]
  ring


end
end Theory.KitaevCut.CutBits
