import GreenTableDigits

/-!
# A single integer equation for all quadratic recurrences
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable (X Y : Sq k) (C : ℕ → Sq k) (P : ℕ → ℤ)
variable {u B : ℤ}

def diff (a b : Fin k) (i : ℕ) : ℤ := mult X (C i) a b + mult Y (prev C i) a b +
  prev (prev C) i a b - (if a = b then P i else 0)

theorem prev_bound (hu : 0 ≤ u) (hc : ∀ i ≤ m, ∀ a b, |C i a b| ≤ u) :
    ∀ i ≤ m, ∀ a b, |prev C i a b| ≤ u := by
  intro i hi a b
  cases i with
  | zero => simpa [prev] using hu
  | succ i => exact hc i (by omega) a b

theorem diff_bound (hu : 0 ≤ u) (hc : ∀ i ≤ m, ∀ a b, |C i a b| ≤ u)
    (hp : ∀ i ≤ m, |P i| ≤ u) (a b : Fin k) (hi : i ≤ m) :
    |diff X Y C P a b i| ≤ (size X a + size Y a + 2) * u := by
  have h1 := prev_bound C hu hc
  have h2 := prev_bound _ hu h1
  have h : |if a = b then P i else 0| ≤ u := by
    split
    · exact hp _ hi
    · simpa
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (mult_bound X _ (hc i hi) a b)
    (mult_bound Y _ (h1 i hi) a b))) (h2 i hi a b))) h).trans ?_)
  linarith

theorem cast_diff (a b : Fin k) (i : ℕ) :
    (diff X Y C P a b i : ℝ) =
      (matrix X * cast C i + matrix Y * shift (cast C) i +
        shift (shift (cast C)) i - scalar P i • (1 : Matrix (Fin k) (Fin k) ℝ)) a b := by
  have e : cast (prev C) = shift (cast C) := funext (cast_prev C)
  have f : cast (prev (prev C)) = shift (shift (cast C)) :=
    (funext (cast_prev (prev C))).trans (congrArg shift e)
  rw [diff,Int.cast_sub,Int.cast_add,Int.cast_add,cast_mult,cast_mult,← f,← e]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    cast,scalar,Int.cast_ite,Int.cast_zero]
  split <;> simp [matrix]

theorem sum_diff (h0 : C m = 0) (h1 : prev C m = 0) (t : ℝ) (a b : Fin k) :
    (∑ i ∈ Finset.range (m+1), t^i * (diff X Y C P a b i:ℝ)) =
    (pencil (matrix X) (matrix Y) t * series m (cast C) t -
      Green.poly m (scalar P) t • (1 : Matrix (Fin k) (Fin k) ℝ)) a b := by
  have e0 : cast C m = 0 := by ext; simp [cast,h0,matrix]
  have e1 : shift (cast C) m = 0 := by rw [← cast_prev]; ext; simp [cast,h1,matrix]
  have e := series_shift e0 t
  have f := series_shift e1 t
  rw [e,smul_smul,← sq] at f
  rw [pencil,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    ← Matrix.mul_smul,← e,← f]
  simp only [series,Matrix.mul_sum,Matrix.mul_smul,Green.poly,Finset.sum_smul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,cast_diff,Matrix.sub_apply,Matrix.add_apply,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem recurs_of_equal (hu : 0 ≤ u) (hc : ∀ i ≤ m, ∀ a b, |C i a b| ≤ u)
    (hp : ∀ i ≤ m, |P i| ≤ u) (h0 : C m = 0) (h1 : prev C m = 0)
    (hb : 0 < B) (hl : ∀ a, (size X a + size Y a + 2)*u < B)
    (he : pencil (matrix X) (matrix Y) B * series m (cast C) B =
      Green.poly m (scalar P) B • (1 : Matrix (Fin k) (Fin k) ℝ)) (hi : i ≤ m) :
    matrix X * cast C i + matrix Y * shift (cast C) i +
        shift (shift (cast C)) i = scalar P i • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  apply sub_eq_zero.mp
  ext a b
  have h := KitaevCut.PackedCut.residual_real hb (m+1) (diff X Y C P a b)
    (fun j hj => (diff_bound X Y C P hu hc hp a b (Nat.le_of_lt_succ hj)).trans_lt (hl a))
    (by rw [sum_diff _ _ _ _ h0 h1,he,sub_self,Matrix.zero_apply]) i (by omega)
  rw [← cast_diff,h,Int.cast_zero,Matrix.zero_apply]

end
end Theory.KitaevPauli.Ring.GreenTable
