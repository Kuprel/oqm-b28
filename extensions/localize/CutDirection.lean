import Kitaev.Cut.Transitions

/-!
# The parameter direction of the signed charge

A positive determinant root admits a positive unit vector in the kernel.
Vectors at two distinct roots must be orthogonal for the bilinear form
defined by the parameter direction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

def direction : (n : ℕ) → Mat n :=
  Nat.rec (motive := fun n => Mat n) 1
    (fun n A => (fromBlocks A 1 1 (-A) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ))

theorem direction_zero : direction 0 = 1 := rfl

theorem direction_succ (n : ℕ) : direction (n+1) =
    (fromBlocks (direction n) 1 1 (-direction n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := rfl

theorem affine (t c : ℝ) (n : ℕ) :
    D t n = D c n + (t-c) • direction n := by
  induction n with
  | zero =>
    rw [D,D,direction_zero,← add_smul]
    congr 1
    ring
  | succ n ih =>
    change P t 1 (D t n) (T n) = P c 1 (D c n) (T n) + (t-c) •
      fromBlocks (direction n) 1 1 (-(direction n))
    rw [ih,P,P]
    ext (i|i) (j|j) <;> simp <;> ring

theorem direction_symm (n : ℕ) : (direction n)ᵀ = direction n := by
  have h : direction n = D 2 n - D 1 n := by
    rw [affine 2 1,show (2:ℝ)-1=1 by norm_num,one_smul,add_sub_cancel_left]
  rw [h,transpose_sub,(site (by norm_num : (0:ℝ)<2) n).dsym,(site zero_lt_one n).dsym]

theorem direction_sq (n : ℕ) :
    direction n * direction n = ((n:ℝ)+1) • (1 : Mat n) := by
  induction n with
  | zero => simp [direction_zero]
  | succ n ih =>
    change (fromBlocks (direction n) 1 1 (-direction n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
      fromBlocks (direction n) 1 1 (-direction n) = ((↑(n+1 : ℕ) : ℝ)+1) • (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
    rw [fromBlocks_multiply]
    simp only [mul_one,one_mul,neg_mul_neg,ih,add_neg_cancel, Nat.cast_succ]
    ext (i|i) (j|j) <;> by_cases h : i=j <;> simp [h]
    ring

theorem direction_norm (x : Cube n → ℝ) :
    q (direction n) x = ((n:ℝ)+1) * (x ⬝ᵥ x) := by
  rw [q_eq (direction_symm _),direction_sq,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]

theorem root_witness (ht : 0 < t) (hr : (D t n).det = 0) :
    ∃ u, Good (D t n) u 0 := by
  have h := site ht n
  obtain ⟨u,s,k⟩ := exists_good h.dsym h.neg h.conn
  exact ⟨u,zero_of_singular hr k ▸ k⟩

theorem kernel {u : Cube n → ℝ} (h : Good (D t n) u 0) : D t n *ᵥ u = 0 := by
  rw [h.eig,zero_smul]

theorem pairing {u : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0)
    (c : ℝ) (w : Cube n → ℝ) :
    u ⬝ᵥ (D c n *ᵥ w) + (t-c) * (u ⬝ᵥ (direction n *ᵥ w)) = 0 := by
  have h : u ⬝ᵥ (D t n *ᵥ w) = 0 := by
    rw [symm_dot (site ht n).dsym,kernel hu,zero_dotProduct]
  rwa [affine t c,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] at h

theorem same_root {u v : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0)
    (hv : Good (D c n) v 0) (h : 0 < u ⬝ᵥ (direction n *ᵥ v)) : t = c := by
  have e := pairing ht hu c v
  rw [kernel hv,dotProduct_zero,zero_add] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h.ne')

theorem root_quadratic {u : Cube n → ℝ} (hu : Good (D t n) u 0) (c : ℝ) :
    q (D c n) u = ((n:ℝ)+1)*(c-t)^2 := by
  have h := direction_norm u
  rw [hu.unit,mul_one,q] at h
  rw [q,affine c t,add_mulVec,kernel hu,zero_add,smul_mulVec,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,h]
  ring

end
end Theory.KitaevCut.Localization
