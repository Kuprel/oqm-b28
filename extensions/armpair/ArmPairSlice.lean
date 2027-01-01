import ArmBarrierWitness

/-! Split the last bit by the parity of the whole word. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

abbrev V (n : ℕ) := Cube n → ℝ

def sign : Bool → ℝ
  | false => 1
  | true => -1

noncomputable def parity : (n : ℕ) → V n
  | 0 => fun _ => 1
  | n+1 => Sum.elim (parity n) (-(parity n))

noncomputable def pick : (n : ℕ) → Bool → Cube n → Cube (n+1)
  | 0, false, _ => Sum.inl ()
  | 0, true, _ => Sum.inr ()
  | n+1, i, Sum.inl z => Sum.inl (pick n i z)
  | n+1, i, Sum.inr z => Sum.inr (pick n (!i) z)

def part (i : Bool) (w : V (n+1)) : V n := fun z => w (pick n i z)

theorem signs (z : Cube n) : parity n z = 1 ∨ parity n z = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases z with
    | inl z => exact ih z
    | inr z =>
      change -parity n z = 1 ∨ -parity n z = -1
      rcases ih z with h|h <;> simp [h]

theorem at_pick (i : Bool) (z : Cube n) : parity (n+1) (pick n i z) = sign i := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases z with
    | inl z => exact ih i z
    | inr z =>
      change -parity (n+1) (pick n (!i) z) = sign i
      rw [ih]
      cases i <;> simp [sign]

theorem sum_first (w z : V (n+1)) :
    w ⬝ᵥ z = first w ⬝ᵥ first z + second w ⬝ᵥ second z :=
  dot_sum w z

theorem dot (w z : V (n+1)) :
    w ⬝ᵥ z = part false w ⬝ᵥ part false z + part true w ⬝ᵥ part true z := by
  induction n with
  | zero =>
    rw [sum_first w z]
    have h0 (x y : V 0) : x ⬝ᵥ y = x () * y () :=
      Fintype.sum_unique (fun j : Unit => x j * y j)
    rw [h0,h0,h0,h0]
    rfl
  | succ n ih =>
    rw [sum_first w z,ih (first w) (first z),ih (second w) (second z),
      sum_first (part false w) (part false z),sum_first (part true w) (part true z)]
    change _ = (part false (first w) ⬝ᵥ part false (first z) +
      part true (second w) ⬝ᵥ part true (second z)) +
      (part true (first w) ⬝ᵥ part true (first z) +
      part false (second w) ⬝ᵥ part false (second z))
    abel

theorem part_flip (w : V (n+1)) (i : Bool) :
    part i (T (n+1) *ᵥ w) = T n *ᵥ part (!i) w := by
  induction n with
  | zero =>
    rw [show T 0 = 1 from rfl,one_mulVec]
    funext z
    cases i
    · exact T_inl 0 w ()
    · exact T_inr 0 w ()
  | succ n ih =>
    funext z
    cases z with
    | inl z =>
      change (T (n+2) *ᵥ w) (Sum.inl (pick n i z)) = _
      rw [T_inl,T_inl]
      unfold part
      rw [pick,Bool.not_not]
    | inr z =>
      change (T (n+2) *ᵥ w) (Sum.inr (pick n (!i) z)) = _
      rw [T_inr,T_inr]
      rfl

theorem arm_right (w : V (n+1)) (t : ℝ) :
    second (arm t (n+1) *ᵥ w) =
      t • first w - arm t n *ᵥ second w - (2 : ℝ) • (T n *ᵥ second w) := by
  rw [arm_succ,P]
  erw [fromBlocks_mulVec]
  simp only [one_mul,smul_mulVec,one_mulVec,sub_mulVec,neg_mulVec]
  change t • first w + (-(arm t n *ᵥ second w) - (2 : ℝ) • (T n *ᵥ second w)) = _
  abel

end
end Theory.KitaevCut.ArmPair
