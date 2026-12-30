import SpliceArm

/-!
# Reflection transfers the least eigenvalue to the other end
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

theorem other_site (he : 0 < e) (n : ℕ) :
    (other e n)ᵀ = other e n ∧ Neg (other e n * other e n) ∧
      Conn (other e n * other e n) := by
  have h := site he n
  simpa only [Unpin.path,one_smul,other] using
    And.intro (Unpin.path_sym h 1)
      (And.intro (Unpin.path_neg h zero_le_one) (Unpin.path_conn h zero_le_one))

theorem other_pos (he : 0 < e) {v : Cube n → ℝ} (hv : Good (other e n) v s) :
    0 < s := by
  apply Unpin.end_pos (site he n) he (u := v)
  simpa only [Unpin.path,one_smul,other] using hv

theorem compare {A B H : Mat n} {u v : Cube n → ℝ}
    (h : Hᵀ * H = 1) (hi : H*A = B*H)
    (hu : Good A u s) (hv : Good B v t) : t^2 ≤ s^2 := by
  have norm : H *ᵥ u ⬝ᵥ (H *ᵥ u) = 1 := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h,one_mulVec,hu.unit]
  have a := hv.least (H *ᵥ u)
  rwa [q,norm,mul_one,mulVec_mulVec,← hi,← mulVec_mulVec,hu.eig,mulVec_smul,
    smul_dotProduct,dotProduct_smul,norm,smul_eq_mul,smul_eq_mul,mul_one,← pow_two] at a

theorem twin (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    ∃ v, Good (other e n) v s ∧ ∀ i, 0 < v i := by
  obtain ⟨a,b,c⟩ := other_site he n
  obtain ⟨v,r,hv⟩ := exists_good a b c
  obtain ⟨H,h⟩ := exists_dual e n
  have f : H * arm e n = other e n * H := by
    rw [arm,other,mul_add,h.charge,h.right,add_mul]
  have g : H * other e n = arm e n * H := by
    rw [arm,other,mul_add,h.charge,h.left,add_mul]
  have h1 : Hᵀ * H = 1 := mul_eq_one_comm.mp h.iso
  have eq := le_antisymm (compare h1 f hu hv) (compare h1 g hv hu)
  have h2 : r = s := by nlinarith [other_pos he hv,signed_lower he hu]
  subst r
  exact ⟨v,hv,hv.pos b c⟩

def coupled (n : ℕ) := box (L n) (1 : Bit) (T n)
def split (e : ℝ) (n : ℕ) :=
  box (arm e n) X (1 : Mat n) + box (1 : Mat n) Z (other e n)

theorem join_eq (e : ℝ) (n : ℕ) :
    split e n = D e (n+1+n) + coupled n := by
  rw [d_join e n n,coupled,sub_add_cancel]; rfl

theorem coupled_sq (he : 0 < e) (n : ℕ) : coupled n * coupled n = 1 := by
  rw [coupled,box_mul,L_sq,one_mul,(site he n).tsq,box_one]

theorem coupled_tr (he : 0 < e) (n : ℕ) : (coupled n)ᵀ = coupled n := by
  rw [coupled,box_tr,L_symm,transpose_one,(site he n).tsym]

theorem split_tr (he : 0 < e) (n : ℕ) : (split e n)ᵀ = split e n := by
  rw [join_eq,transpose_add,(site he _).dsym,coupled_tr he]

theorem split_sq (e : ℝ) (n : ℕ) :
    split e n * split e n =
      box (arm e n * arm e n) 1 (1 : Mat n) +
      box (1 : Mat n) 1 (other e n * other e n) := by
  simp only [split,add_mul,mul_add,box_mul,X_sq,Z_sq,ZX,box_neg,one_mul,mul_one]
  abel

theorem split_neg (he : 0 < e) (n : ℕ) :
    Neg (split e n * split e n) := by
  obtain ⟨_,h⟩ := has_site he n
  have hn := (other_site he n).2.1
  rw [split_sq]
  intro a b hab
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n n).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n n).surjective b
  rw [Matrix.add_apply,box_at,box_at]
  by_cases hi : i = j
  · subst j
    rw [Matrix.one_apply_eq,one_mul,one_mul]
    by_cases hx : x=x'
    · subst x'
      have hne : y ≠ y' := by intro hy;subst y';contradiction
      rw [Matrix.one_apply_eq,Matrix.one_apply_ne hne,mul_zero,zero_add,one_mul]
      exact hn _ _ hne
    · rw [Matrix.one_apply_ne hx,zero_mul,add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (h.neg _ _ hx) (nn_one _ _ _)
  · rw [Matrix.one_apply_ne hi]
    simp

end
end Theory.KitaevCut.Splice
