import RenewalMachine

/-!
# A row, two transition maps and a column

The two extra vectors are specified by their linear systems. Their
meaning as sums over zero runs follows from geometric decay.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

abbrev Column (E : Type) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

structure Model (E : Type) [AddCommGroup E] [Module ℝ E] where
  T : Bool → E →ₗ[ℝ] E
  a : E
  b : Column E
  p : E
  q : Column E

namespace Model

variable (M : Model E)

def step (i : Bool) : E → E := M.T i
def read (z : E) (b : Column E) := series M.step b z
def W := M.read M.a M.b
def hit (b : Column E) : Column E := b.comp (M.T true)

variable (z w : E) (b c : Column E) (s : ℝ)

@[simp] theorem read_nil : M.read z b [] = b z := rfl

@[simp] theorem read_head (i : Bool) : tailAt i (M.read z b) = M.read (M.T i z) b := rfl

theorem read_last : stripRight (M.read z b) = M.read z (M.hit b) := by
  funext u
  simp [stripRight,read,series,walk_append,hit,step]

theorem read_add : M.read (z+w) b = M.read z b + M.read w b := by
  funext u
  induction u generalizing z w with
  | nil => simp
  | cons i u ih =>
    change M.read (M.T i (z+w)) b u = M.read (M.T i z) b u + M.read (M.T i w) b u
    rw [map_add,ih]; rfl

theorem read_smul : M.read (s • z) b = s • M.read z b := by
  funext u
  induction u generalizing z with
  | nil => simp
  | cons i u ih =>
    change M.read (M.T i (s • z)) b u = s * M.read (M.T i z) b u
    rw [map_smul,ih]; rfl

theorem read_sub : M.read (z-w) b = M.read z b - M.read w b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w, read_add, read_smul, neg_one_smul, sub_eq_add_neg]

theorem read_column : M.read z (s • b + c) = s • M.read z b + M.read z c := by
  rfl

/-- The two one-bit sums are solved by p and q. -/
structure Ends : Prop where
  left : M.p - M.T false M.p = M.a
  right : M.q - M.q.comp (M.T false) = M.b

/-- A sufficient condition on the two columns for summability. -/
structure Stable (r : ℝ) : Prop where
  main : Certified r M.step M.b
  last : Certified r M.step M.q

variable {M} {r : ℝ}

theorem Stable.main_weight (hs : M.Stable r) : Weighted r M.W :=
  hs.main.weighted _

theorem subtract_shift {f : ℕ → ℝ} (h : Summable f) :
    ∑' k, (f k - f (k+1)) = f 0 := by
  have hs : Summable (fun k => f (k+1)) := h.comp_injective Nat.succ_injective
  rw [h.tsum_sub hs, h.tsum_eq_zero_add, add_sub_cancel_right]

theorem left_sum (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) :
    leftRun M.W = M.read M.p M.b := by
  let f := M.read M.p M.b
  have hf : Decays f := (hs.main.weighted M.p).decay hr
  have hw : M.W = f - tailAt false f := by
    change M.read M.a M.b = _ - M.read (M.T false M.p) M.b
    rw [← M.read_sub, he.left]
  funext w
  have h := run_summable hf (op := front) (fun k n => size_front n f k) w
  have hg (k : ℕ) : front k M.W w = front k f w - front (k+1) f w := by
    rw [hw]
    simp [front, List.replicate_succ, tailAt]
  rw [leftRun,run]
  simp only [hg]
  rw [subtract_shift h]
  rfl

theorem right_sum (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) :
    run back M.W = M.read M.a M.q := by
  let f := M.read M.a M.q
  have hf : Decays f := (hs.last.weighted M.a).decay hr
  have hw (w : Word) : M.W w = f w - f (w ++ [false]) := by
    unfold W f read series
    rw [← he.right,walk_append]
    rfl
  funext w
  have h := run_summable hf (op := back) (fun k n => size_back n f k) w
  have hg (k : ℕ) : back k M.W w = back k f w - back (k+1) f w := by
    simp [back,hw,List.replicate_succ',List.append_assoc]
  rw [run]
  simp only [hg]
  rw [subtract_shift h]
  simp [back,f]

end Model
end
end Theory.KitaevCut.Renewal.Machine
