import PropagationBits

/-!
# Bounds on bilinear forms

The bound is stable under adjoining an unused bit and under
multiplication by a bit flip. The coefficient does not depend on
the number of bits to the right.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def Bound (A : Mat n) (c : ℝ) : Prop :=
  ∀ u v, 2 * (u ⬝ᵥ (A *ᵥ v)) ≤ c * (u ⬝ᵥ u + v ⬝ᵥ v)

variable {A B : Mat n}

theorem Bound.mono (hA : Bound A a) (h : a ≤ b) : Bound A b :=
  fun u v => (hA u v).trans (mul_le_mul_of_nonneg_right h
    (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)))

theorem Bound.add (hA : Bound A a) (hB : Bound B b) : Bound (A+B) (a+b) := by
  intro u v
  rw [add_mulVec,dotProduct_add,mul_add,add_mul];exact add_le_add (hA u v) (hB u v)

theorem Bound.neg (hA : Bound A a) : Bound (-A) a := by
  intro u v
  simpa only [neg_mulVec,dotProduct_neg,neg_dotProduct,neg_neg] using hA (-u) v

theorem Bound.scale (hA : Bound A a) (hc : 0 ≤ c) : Bound (c • A) (c*a) := by
  intro u v
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA u v) hc

theorem bound_flip (n i : ℕ) : Bound (bit n i) 1 := by
  intro u v
  have h := dot_self_nonneg (u - bit n i *ᵥ v)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,unit_image (bit_tr n i) (bit_sq n i),
    dotProduct_comm (bit n i *ᵥ v)] at h
  linarith

theorem Bound.left (hA : Bound A a) (i : ℕ) : Bound (bit n i * A) a := by
  intro u v
  have h := hA (bit n i *ᵥ u) v
  rw [← mulVec_mulVec,symm_dot (bit_tr n i)]
  rwa [unit_image (bit_tr n i) (bit_sq n i)] at h

theorem Bound.right (hA : Bound A a) (i : ℕ) : Bound (A * bit n i) a := by
  intro u v
  have h := hA u (bit n i *ᵥ v)
  rwa [unit_image (bit_tr n i) (bit_sq n i),mulVec_mulVec] at h

def alt (A : Mat n) : Mat (n+1) := fromBlocks A 0 0 (-A)
def lower (A : Mat n) : Mat (n+1) := fromBlocks 0 0 0 A

theorem bound_zero (n : ℕ) : Bound (0 : Mat n) 0 := by
  intro u v
  simp

theorem bound_blocks (hA : Bound A a) (hB : Bound B a) :
    Bound (n := n+1) (fromBlocks A 0 0 B) a := by
  intro u v
  erw [fromBlocks_mulVec,dot_sum,dot_sum u u,dot_sum v v]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero]
  linarith! only [hA (u ∘ Sum.inl) (v ∘ Sum.inl),hB (u ∘ Sum.inr) (v ∘ Sum.inr)]

theorem Bound.alt (hA : Bound A a) : Bound (Propagation.alt A) a :=
  bound_blocks hA hA.neg

theorem Bound.low (hA : Bound A a) (ha : 0 ≤ a) : Bound (lower A) a :=
  bound_blocks ((bound_zero n).mono ha) hA

theorem alt_mul (A B : Mat n) : alt A * dup B = alt (A*B) := by
  rw [alt,dup,alt]
  erw [fromBlocks_multiply]
  simp
  rfl

theorem mul_alt (A B : Mat n) : dup A * alt B = alt (A*B) := by
  rw [dup,alt,alt]
  erw [fromBlocks_multiply]
  simp
  rfl

theorem alt_add (A B : Mat n) : alt A + alt B = alt (A+B) := by
  rw [alt,alt,alt]
  erw [fromBlocks_add]
  simp [add_comm]
  rfl

theorem alt_front (A : Mat n) : alt A * T (n+1) + T (n+1) * alt A = 0 := by
  rw [alt,T]
  erw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
  simp
  ext (i|i) (j|j) <;> rfl

end
end Theory.KitaevCut.Propagation
