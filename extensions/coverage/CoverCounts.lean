import CoverSingle

/-!
# Two finite bounds for every integer column
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem at_origin (n k i : ℕ) : (number (vac n) k i:ℝ) = part n k i (vac n) := rfl

theorem from_starts (n k i : ℕ) :
    (initial n k i:ℝ) = part n k i (vac n) + singleSum (part n k i) := by
  unfold Odds.initial
  rw [Nat.cast_add,extract,at_origin]
  rfl

theorem from_next (n k i : ℕ) :
    (nextHome n k i:ℝ) = part n k (i+1) (vac n) := rfl

theorem adjacent (n k i : ℕ) :
    2*((i:ℝ)+1)*nextHome n k i ≤ 3*((k:ℝ)-i)*number (vac n) k i := by
  have h := Shade.position (empty_cone n) k i
  rwa [atZero_dot,atZero_dot,← from_next,← at_origin] at h

theorem upper_single {v : Vec n} (hv : Fourier v) : singleSum v ≤ n * v (vac n) := by
  induction n with
  | zero => change 0 ≤ (↑(0:ℕ):ℝ)*_;simp
  | succ n ih =>
    have h := Arrow.at_vac ((split_iff _).mp hv).2
    rw [Pi.sub_apply,sub_nonneg] at h
    rw [single_step,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih hv.top) h

theorem upper (n k i : ℕ) :
    initial n k i ≤ (1+n) * number (vac n) k i := by
  have h : (initial n k i:ℝ) ≤ (1+(n:ℝ))*number (vac n) k i := by
    rw [from_starts,at_origin,add_mul,one_mul]
    exact add_le_add le_rfl (upper_single (part_cone _ _ _).2)
  exact_mod_cast h

theorem lower (n k i : ℕ) :
    (1 + ((n:ℝ)+1)*fraction n^k) * number (vac (n+1)) k i ≤ initial (n+1) k i := by
  rw [from_starts,at_origin,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (singles n k i)

theorem lower_integer (n k i : ℕ) :
    ((n+4)^k + (n+1)*n^k)*number (vac (n+1)) k i ≤ (n+4)^k*initial (n+1) k i := by
  have h := lower n k i
  have h' : (((n:ℝ)+4)^k + ((n:ℝ)+1)*n^k)*number (vac (n+1)) k i ≤
      ((n:ℝ)+4)^k*initial (n+1) k i := by
    rw [fraction,div_pow] at h
    convert mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ ((n:ℝ)+4)^k) using 1
    field_simp
  exact_mod_cast h'

end
end Theory.KitaevCut.Cover
