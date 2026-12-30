import RayBlend

/-!
# An injective integer evaluation on a bounded cube

The scale at a node is the radix raised to the size of one child.
This lets one check a vector equality by one scalar equality, provided
each coordinate of the difference is strictly smaller than the radix.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def scale (n : ℕ) : ℤ := ((1 : ℕ) <<< (448 * 2^n) : ℕ)

theorem scale_pos (n : ℕ) : 0 < scale n := by
  simp only [scale,Nat.shiftLeft_eq]
  positivity

theorem scale_step (n : ℕ) : scale (n+1) = scale n * scale n := by
  simp only [scale,Nat.shiftLeft_eq,one_mul,← Nat.cast_mul,← pow_add]
  rw [pow_succ]
  congr 2
  ring

def place (n : ℕ) : Vec n :=
  Nat.rec (motive := fun i => Vec i) (fun _ => 1) (fun k x =>
    Sum.elim x (fun i => scale k * x i)) n

def code (x : Vec n) : ℤ := inner (place n) x

theorem code_eq (x : Vec n) : code x = place n ⬝ᵥ x := inner_eq _ _

theorem code_step (x : Vec (n+1)) : code x =
    code (n := n) (fun i => x (Sum.inl i)) +
      scale n * code (n := n) (fun i => x (Sum.inr i)) := by
  change total n (fun i => place n i * x (Sum.inl i)) +
    total n (fun i => scale n * place n i * x (Sum.inr i)) =
    total n (fun i => place n i * x (Sum.inl i)) +
    scale n * total n (fun i => place n i * x (Sum.inr i))
  simp only [total_eq,Finset.mul_sum,mul_assoc]

theorem code_bound (x : Vec n) (hx : ∀ i, |x i| < (2:ℤ)^448) :
    |code x| < scale n := by
  induction n with
  | zero =>
    change |1 * x ()| < (2:ℤ)^448
    rw [one_mul]
    exact hx ()
  | succ n ih =>
    have a := ih (fun i => x (Sum.inl i)) fun i => hx _
    have b := ih (fun i => x (Sum.inr i)) fun i => hx _
    rw [code_step,scale_step]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (scale_pos n)]
    nlinarith [scale_pos n]

theorem code_zero (x : Vec n) (hx : ∀ i, |x i| < (2:ℤ)^448) (e : code x = 0) :
    x = 0 := by
  induction n with
  | zero =>
    change 1 * x () = 0 at e
    rw [one_mul] at e
    funext i
    cases i
    exact e
  | succ n ih =>
    let l : Vec n := fun i => x (Sum.inl i)
    let h : Vec n := fun i => x (Sum.inr i)
    have hl : ∀ i, |l i| < (2:ℤ)^448 := fun i => hx _
    have hh : ∀ i, |h i| < (2:ℤ)^448 := fun i => hx _
    rw [code_step] at e
    change code l + scale n * code h = 0 at e
    have dv : scale n ∣ code l := ⟨-code h,by linarith⟩
    have el : code l = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
      have := code_bound l hl
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (scale_pos n)]
      exact this
    have eh : code h = 0 :=
      (mul_eq_zero.mp (show scale n * code h = 0 by linarith)).resolve_left (ne_of_gt (scale_pos n))
    funext i
    cases i with
    | inl j => exact congrFun (ih l hl el) j
    | inr j => exact congrFun (ih h hh eh) j

end
end Theory.KitaevCut.Products.Rays
