import CoverPair

/-!
# All lengths and all prescribed numbers of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem shifted (n k i j : ℕ) (h : j ≤ n) :
    Follows (flipAt (n+1) j) ((fraction n)^k) (part (n+1) k i) := by
  have hx := flip_pos (n+1) j
  obtain ⟨ha,hb⟩ := remove n j h
  obtain ⟨hp,hq⟩ := fraction_bounds n
  induction k generalizing i with
  | zero =>
    intro x _
    rw [pow_zero,one_mul]
    cases i with
    | zero => rw [part_start,flip_free]
    | succ i => rw [part_high (Nat.succ_pos i),mulVec_zero]
  | succ k ih =>
    have hi (i : ℕ) :
        Follows (flipAt (n+1) j) ((fraction n)^(k+1))
          (idle (n+1) *ᵥ part (n+1) k i) := by
      rw [pow_succ,idle,real_natural,add_mulVec,one_mulVec]
      have h₁ := (ih i).weaken (mul_le_of_le_one_right
        (pow_nonneg hp k) hq) (part_cone _ _ i)
      exact h₁.plus ((ih i).step (pow_nonneg hp k) (part_cone _ _ _) ha hx)
    cases i with
    | zero =>
      rw [part_null]
      exact hi 0
    | succ i =>
      rw [part_next]
      apply (hi (i+1)).plus
      rw [pow_succ]
      exact (ih i).step (pow_nonneg hp k) (part_cone _ _ _) hb hx

def atZero (n : ℕ) : Vec n := Pi.single (vac n) 1

theorem atZero_apply (n : ℕ) (i : Cube n) :
    atZero n i = if i = vac n then 1 else 0 := by
  rw [atZero,Pi.single_apply]

theorem atZero_dot (v : Vec n) : atZero n ⬝ᵥ v = v (vac n) := by
  rw [atZero,single_dotProduct,one_mul]

theorem empty_cone (n : ℕ) : Cone (atZero n) := by
  induction n with
  | zero =>
    have h (i : Cube 0) : 0 ≤ atZero 0 i := by
      rw [atZero_apply]
      split <;> norm_num
    exact ⟨h,h (vac 0)⟩
  | succ n ih =>
    refine ⟨?_,?_⟩
    · intro i
      unfold atZero
      rw [Pi.single_apply]
      split <;> norm_num
    · have h : kept (atZero (n+1)) = atZero n := by
        funext i
        change atZero (n+1) (Sum.inl i) = atZero n i
        refine (atZero_apply (n+1) (Sum.inl i)).trans ?_
        rw [atZero_apply n i]
        by_cases hi : i = vac n
        · rw [ite_eq_left hi,ite_eq_left (by rw [hi];rfl)]
        · rw [ite_eq_right hi]
          exact ite_eq_right (by intro e;exact hi (Sum.inl.inj e))
      have g : added (atZero (n+1)) = 0 := by
        funext i
        change atZero (n+1) (Sum.inr i) = 0
        refine (atZero_apply (n+1) (Sum.inr i)).trans ?_
        exact ite_eq_right (by intro h; cases h)
      rw [split_iff,h,g,add_zero,sub_zero]
      exact ⟨ih.2,ih.2⟩

end
end Theory.KitaevCut.Cover
