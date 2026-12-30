import RenewalSplice

/-!
# Restoring the two endpoint shifts

The right metric supplies its lower bound after parity projection.
The other restored term is nonnegative by a one-sided storage test.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section
variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable {a : Ports I L} {b : Ports J R} {X : Word → Matrix I J ℝ}
variable {K D E : Matrix I I ℝ} {H F U : Matrix J J ℝ} {n : ℕ}

omit [Fintype R] in
theorem free (b : Ports J R) (hu : U.PosSemidef) : (test b U 0).PosSemidef := by
  simpa only [test,pull, sub_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    conjTranspose_eq_transpose_of_trivial] using hu.conjTranspose_mul_mul_same b.root

theorem left (b : Ports J R) (ha : (test a K D).PosSemidef) (hd : D.PosSemidef)
    (hu : U.PosSemidef) (hx : shortState n X) (hl : ∀ w, ∃ Y, Link a b X w Y) :
    0 ≤ nodes n (value X K U) := by
  have h := splice ha (free b hu) hx hl
  simp only [remainder,sub_zero,show ∀ x : Matrix I J ℝ, box K 0 x = 0 from
    fun x => by simp [box],show ∀ x : Matrix I J ℝ, box D 0 x = 0 from
    fun x => by simp [box],zero_add,add_zero] at h
  exact le_trans (box_nn hd hu _) h

theorem right (a : Ports I L) (hb : (test b H F).PosSemidef) (hf : F.PosSemidef)
    (he : E.PosSemidef) (hx : shortState n X) (hl : ∀ w, ∃ Y, Link a b X w Y) :
    0 ≤ nodes n (value X E H) := by
  have h := splice (free a he) hb hx hl
  have z (P : Matrix J J ℝ) (x : Matrix I J ℝ) : box 0 P x = 0 := by simp [box]
  simp only [remainder,z,add_zero] at h
  exact le_trans (box_nn he hf _) h

theorem restore (ha : (test a K D).PosSemidef)
    (hb : (test b H F).PosSemidef) (hd : D.PosSemidef) (hu : U.PosSemidef)
    (hx : shortState n X) (hl : ∀ w, ∃ Y, Link a b X w Y)
    {δ γ m q : ℝ} (hd0 : 0 ≤ δ) (hg : 0 ≤ γ)
    (hmetric : m ≤ nodes n (value X E (H + δ • U)))
    (hend : 0 ≤ remainder D K F H (X []) (X [false]) (X [true]) + q) :
    γ * m ≤ nodes n (value X (K + γ • E) (H + δ • U)) + q := by
  have hv : value X (K + γ • E) (H + δ • U) =
      value X K H + δ • value X K U + γ • value X E (H + δ • U) := by
    funext w
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,box_add_left,
      box_scalar_left,box_add_right,box_scalar_right]
    ring
  rw [hv,nodes_add,nodes_add,nodes_smul,nodes_smul]
  have h0 := splice ha hb hx hl
  have h1 := mul_nonneg hd0 (left b ha hd hu hx hl)
  have h2 := mul_le_mul_of_nonneg_left hmetric hg
  linarith only [h0,h1,h2,hend]

end
end Theory.KitaevCut.Renewal.Ends
