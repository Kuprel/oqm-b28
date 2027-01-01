import CoverExchange

/-!
# Removing one site without losing commutation
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def Removal (A X : Mat n) (m : ℕ) : Prop :=
  ∃ B C : Mat n, A = B+C ∧ Budget B m ∧ Budget C 1 ∧ X*B=B*X

theorem total (n : ℕ) : Budget (plain n) n ∧ Budget (paint n) n := by
  induction n with
  | zero =>
    rw [plain_zero,paint_zero,Nat.cast_zero]
    exact ⟨budget_zero _,budget_zero _⟩
  | succ n ih =>
    rw [still_split,active_split,Nat.cast_succ]
    exact ⟨ih.1.up.plus (still_cost _),ih.2.up.plus (active_cost _)⟩

theorem Removal.up {A X : Mat n} {B : Mat (n+1)} (h : Removal A X m)
    (hb : Budget B 1) (hx : twin X*B=B*twin X) :
    Removal (twin A+B) (twin X) (m+1) := by
  obtain ⟨P,Q,rfl,hp,hq,he⟩ := h
  refine ⟨twin P+B,twin Q,?_,?_,hq.up,?_⟩
  · rw [twin_add,add_right_comm]
  · rw [Nat.cast_succ]
    exact hp.up.plus hb
  · rw [mul_add,add_mul,lift_exchange he,hx]

theorem remove (n j : ℕ) (h : j ≤ n) :
    Removal (plain (n+1)) (flipAt (n+1) j) n ∧
      Removal (paint (n+1)) (flipAt (n+1) j) n := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact ⟨⟨_,_,still_split 0,(total 0).1.up,still_cost _,first_exchange _⟩,
      ⟨_,_,active_split 0,(total 0).2.up,active_cost _,first_exchange _⟩⟩
  | succ n ih =>
    cases j with
    | zero =>
      exact ⟨⟨_,_,still_split _,(total _).1.up,still_cost _,first_exchange _⟩,
        ⟨_,_,active_split _,(total _).2.up,active_cost _,first_exchange _⟩⟩
    | succ j =>
      obtain ⟨ha,hb⟩ := ih j (Nat.le_of_succ_le_succ h)
      rw [still_split,active_split,flipAt]
      exact ⟨ha.up (still_cost _) (with_still _ _),hb.up (active_cost _) (with_active _ _)⟩

end
end Theory.KitaevCut.Cover
