import ShadeStable

/-!
# A correction term that is nonnegative in the transform basis
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

noncomputable def hold : ∀ n, Mat n
  | 0 => 0
  | n+1 => (fromBlocks (hold n + (4:ℝ) • (1 - J n)) 0 0 (hold n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

def reserve (n : ℕ) := hold n + (4:ℝ) • (1 - J n)

theorem halves_hold (x : Vec (n+1)) :
    kept (hold (n+1) *ᵥ x) = hold n *ᵥ kept x +
      (4:ℝ) • (kept x - J n *ᵥ kept x) ∧
    added (hold (n+1) *ᵥ x) = hold n *ᵥ added x := by
  have h := block_pair (hold n + (4:ℝ) • (1-J n)) 0 0 (hold n) x
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · rw [zero_mulVec,add_zero,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec]
  · rw [zero_mulVec,zero_add]

theorem Fourier.retain {x : Vec n} (hx : Fourier x) : Fourier (hold n *ᵥ x) := by
  induction n with
  | zero => rw [hold,zero_mulVec];exact nil _
  | succ n ih =>
    obtain ⟨h,g⟩ := (split_iff _).mp hx
    rw [split_iff,(halves_hold _).1,(halves_hold _).2]
    have e := hx.top.double.2.scale (by norm_num : (0:ℝ) ≤ 4)
    rw [add_right_comm,← mulVec_add,add_sub_right_comm,← mulVec_sub]
    exact ⟨(ih h).add e,(ih g).add e⟩

theorem Fourier.save {x : Vec n} (hx : Fourier x) : Fourier (reserve n *ᵥ x) := by
  rw [reserve,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec]
  exact hx.retain.add (hx.double.2.scale (by norm_num))

theorem entry (x y : Cube n) :
    2 * paint n x y + reserve n x y ≤ 3 * plain n x y := by
  induction n with
  | zero =>
    rw [paint_zero,plain_zero,reserve,hold,J]
    simp
  | succ n ih =>
    rw [reserve,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,
      plain_eq,paint_eq,hold,J]
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have h := ih x y
        by_cases hxy : x = y
        · subst y;simp [reserve] at h ⊢;split <;> linarith only [h]
        · simp [reserve,hxy] at h ⊢
          split
          · next hz => exact (hxy (Sum.inl.inj hz)).elim
          · linarith only [h]
      | inr y =>
        simp;linarith
    | inr x =>
      cases y with
      | inl y =>
        simp;linarith
      | inr y =>
        have h := ih x y
        have hj : 0 ≤ J n x y := by rw [← both_eq];positivity
        by_cases hxy : x = y
        · subst y;simp [reserve] at h ⊢;split <;> linarith only [h,hj]
        · simp [reserve,hxy] at h ⊢
          split
          · next hz => exact (hxy (Sum.inr.inj hz)).elim
          · linarith only [h,hj]

end
end Theory.KitaevCut.Shade
