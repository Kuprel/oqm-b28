import PropagationStep

/-!
# Splitting off the first block of the charge

After changing the basis of the intervening bit the two block charges
anticommute. The remaining coupling is a symmetric involution.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def front (t : ℝ) (n m : ℕ) : Mat (n+1+m) :=
  box (arm t m) X (1 : Mat n)

def back (t : ℝ) (n m : ℕ) : Mat (n+1+m) :=
  box (1 : Mat m) Z (arm t n + T n)

def bridge (n m : ℕ) : Mat (n+1+m) := box (L m) 1 (T n)

theorem join_charge (ht : 0 < t) (r : ℝ) (n m : ℕ) :
    charge t r (n+1+m) = front t n m + back t n m -
      (bridge n m + (t-r) • T (n+1+m)) := by
  have e : ∀ l : ℕ, 0 < l → charge t r l = arm t l - (t-r) • T l := by
    rintro (_|l) hl
    · omega
    · rw [charge,vary ht t r,insert_end ht,← neg_sub,neg_smul];abel
  rw [e _ (by omega),front,back,bridge,arm,d_join,l_join,arm,arm]
  simp only [box_add']
  abel

theorem front_tr (ht : 0 < t) (n m : ℕ) :
    (front t n m)ᵀ = front t n m := by
  rw [front,box_tr,(has_site ht m).choose_spec.dsym,X_tr,transpose_one]

theorem back_tr (ht : 0 < t) (n m : ℕ) :
    (back t n m)ᵀ = back t n m := by
  rw [back,box_tr,transpose_one,Z_tr,transpose_add,(has_site ht n).choose_spec.dsym,
    (site ht n).tsym]

theorem anticommute (t : ℝ) (n m : ℕ) :
    front t n m * back t n m + back t n m * front t n m = 0 := by
  simp only [front,back,box_mul,ZX,one_mul,mul_one,box_neg,add_neg_cancel]

theorem bridge_tr (ht : 0 < t) (n m : ℕ) :
    (bridge n m)ᵀ = bridge n m := by
  rw [bridge,box_tr,L_symm,transpose_one,(site ht n).tsym]

theorem bridge_square (ht : 0 < t) (n m : ℕ) : bridge n m * bridge n m = 1 := by
  rw [bridge,box_mul,L_sq,one_mul,(site ht n).tsq,box_one]

theorem front_lower (ht : 0 < t) {u : Cube (n+1+m) → ℝ} (hu : u ⬝ᵥ u = 1) :
    total t m ≤ q (front t n m) u := by
  obtain ⟨x,s,hx⟩ := exists_arm ht m
  have h := (has_site ht m).choose_spec
  have hn : Neg (front t n m * front t n m) := by
    rw [front,box_mul,X_sq,one_mul]
    intro a b hab
    obtain ⟨⟨z,i,y⟩,rfl⟩ := (pack n m).surjective a
    obtain ⟨⟨z',i',y'⟩,rfl⟩ := (pack n m).surjective b
    rw [box_at]
    by_cases hi : i = i'
    · subst i'
      rw [Matrix.one_apply_eq,one_mul]
      by_cases hz : z = z'
      · subst z'
        have hy : y ≠ y' := by intro he;subst y';contradiction
        rw [Matrix.one_apply_ne hy,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (h.neg _ _ hz) (one_pos _ _ _)
    rw [Matrix.one_apply_ne hi,zero_mul,mul_zero]
  have hp : ∀ k, 0 < tensor x 1 (1 : Cube n → ℝ) k := by
    intro k
    obtain ⟨⟨z,i,y⟩,rfl⟩ := (pack n m).surjective k
    simpa [tensor_at] using arm_positive ht hx z
  have he : front t n m *ᵥ tensor x 1 (1 : Cube n → ℝ) =
      s • tensor x 1 (1 : Cube n → ℝ) := by
    rw [front,tensor_mul,hx.eig,one_mulVec,show X *ᵥ (1 : Bool → ℝ) = 1 by
      ext i;cases i <;> norm_num [mulVec,dotProduct,X,Fintype.sum_bool]]
    ext a
    simp [tensor]
  have g := bottom_of_eigen (front_tr ht n m) hn hp he u
  rwa [hu,mul_one,← total_eq ht hx] at g

end
end Theory.KitaevCut.Propagation
