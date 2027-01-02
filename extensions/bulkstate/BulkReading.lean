import BulkSlots

/-! Sum the translates that fit, then divide by the length of the whole chain. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
def finite (α : ℝ) (w : ℕ) := (State.minimum w α).choose

theorem finite_ground (α : ℝ) (w : ℕ) :
    (finite α w).eval (lineSq w α) = 2 * cutE α (w+1) :=
  (State.minimum w α).choose_spec

def reading (α : ℝ) (X : Register (n+1)) (w : ℕ) :=
  (∑ i ∈ Finset.range (w-n+1), (finite α w).eval (slot X w i)) / ((w:ℝ)+1)

theorem reading_move (α : ℝ) (X : Register (n+1)) (d : ℕ) :
    reading α X (n+d) =
    (∑ i ∈ Finset.range (d+1), (finite α (n+d)).eval (move 1 X d i)) / (((n+d:ℕ):ℝ)+1) := by
  simp only [reading,Nat.add_sub_cancel_left,slot_move]

theorem adjoint_move (X : Register (n+1)) (d i : ℕ) :
    (move 1 X d i)ᴴ = move 1 (Xᴴ) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move,back_star,front_star,conjTranspose_one,ih]

theorem slot_bound (α : ℝ) (X : Register (n+1)) {w : ℕ} (h : n ≤ w) (i : ℕ) :
    |(finite α w).eval (slot X w i)| ≤ ‖X + Xᴴ‖ / 2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [slot_move]
  let p := finite α (n+d)
  have h₁ (Y : Register (n+1)) (hy : Yᴴ = Y) :
      p.eval (move 1 Y d i) ≤ ‖Y‖ := by
    simpa only [map_smul,p.unit,smul_eq_mul,mul_one] using p.mono (move_upper hy d i)
  have h₂ : (X + Xᴴ)ᴴ = X + Xᴴ := by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm (Xᴴ)]
  have a := h₁ _ h₂
  have b := h₁ _ (show (-(X + Xᴴ))ᴴ = -(X + Xᴴ) by rw [conjTranspose_neg,h₂])
  rw [move_add,← adjoint_move,map_add,p.adjoint] at a
  rw [move_neg,norm_neg,move_add,← adjoint_move,map_neg,map_add,p.adjoint] at b
  change |p.eval _| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem reading_bound (α : ℝ) (X : Register (n+1)) {w : ℕ} (h : n ≤ w) :
    |reading α X w| ≤ ‖X + Xᴴ‖ / 2 := by
  rw [reading,abs_div,abs_of_pos (show 0 < (w:ℝ)+1 by positivity),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => slot_bound α X h i)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show w-n+1 ≤ w+1 by omega)

theorem reading_one (α : ℝ) (n : ℕ) {w : ℕ} (h : n ≤ w) :
    reading α (1 : Register (n+1)) w = 1 - (n:ℝ)/((w:ℝ)+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [reading_move,move_one,State.unit,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem reading_positive (α : ℝ) {X : Register (n+1)} (hX : 0 ≤ X)
    {w : ℕ} (h : n ≤ w) : 0 ≤ reading α X w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [reading_move]
  refine div_nonneg (Finset.sum_nonneg fun i _ => State.positive _ ?_) (by positivity)
  have t := move_mono hX d i
  have z := move_smul 0 1 X d i
  rw [zero_smul,zero_smul] at z
  rwa [z] at t

theorem reading_add (α : ℝ) (X Y : Register (n+1)) {w : ℕ} (h : n ≤ w) :
    reading α (X+Y) w = reading α X w + reading α Y w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [reading_move,move_add,map_add,Finset.sum_add_distrib,add_div]

theorem reading_smul (α r : ℝ) (X : Register (n+1)) {w : ℕ} (h : n ≤ w) :
    reading α (r • X) w = r * reading α X w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [reading_move,move_smul,map_smul,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]

theorem reading_adjoint (α : ℝ) (X : Register (n+1)) {w : ℕ} (h : n ≤ w) :
    reading α (Xᴴ) w = reading α X w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [reading_move,← adjoint_move,State.adjoint]

end
end Theory.KitaevBlock.Bulk
