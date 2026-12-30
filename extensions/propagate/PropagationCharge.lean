import PropagationForm

/-!
# Anticommutator bounds for products of flips

Here the length counts all free bits, including the variable first bit.
The cost of a flip depends only on its distance from the left end.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def charge (t r : ℝ) : (n : ℕ) → Mat n
  | 0 => arm t 0
  | n+1 => insertSite t r n

theorem homogeneous (ht : 0 < t) (n : ℕ) : charge t t n = arm t n := by
  cases n with
  | zero => rfl
  | succ n => exact insert_end ht n

theorem charge_tr (ht : 0 < t) (r : ℝ) (n : ℕ) :
    (charge t r n)ᵀ = charge t r n := by
  cases n with
  | zero => exact (has_site ht 0).choose_spec.dsym
  | succ n => exact insert_symm ht r n

def firstPart (r : ℝ) (n : ℕ) : Mat (n+1) :=
  r • T (n+1) - (2:ℝ) • lower (T n)

theorem charge_step (ht : 0 < t) (r : ℝ) (n : ℕ) :
    charge t r (n+1) = alt (charge t t n) + firstPart r n := by
  rw [charge,homogeneous ht,firstPart,sub_eq_add_neg,← neg_smul,alt,insert_eq ht,T,lower]
  erw [fromBlocks_smul,fromBlocks_smul,fromBlocks_add,fromBlocks_add]
  simp [sub_eq_add_neg]
  rfl

theorem firstPart_bound (hr : 0 ≤ r) (hrt : r ≤ t) (n : ℕ) :
    Bound (firstPart r n) (t+2) := by
  have a := (bound_flip (n+1) 0).scale hr
  have b := ((bound_flip n 0).low zero_le_one).scale (show (0:ℝ) ≤ 2 by norm_num)
  rw [bit_first,mul_one] at a b
  rw [firstPart,sub_eq_add_neg]
  exact (a.add b.neg).mono (by linarith)

def cost (t : ℝ) (i : ℕ) : ℝ := 2*(t+2)*(i+1)

theorem anti_bit (ht : 0 < t) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hi : i < n) :
    Bound (charge t r n * bit n i + bit n i * charge t r n) (cost t i) := by
  induction n generalizing r i with
  | zero => omega
  | succ n ih =>
    rw [charge_step ht,add_mul,mul_add,add_add_add_comm]
    have h := firstPart_bound hr hrt n
    have g := (h.right i).add (h.left i)
    cases i with
    | zero =>
      rw [bit_first,alt_front,zero_add]
      rw [bit_first] at g
      exact g.mono (by simp [cost];linarith)
    | succ i =>
      rw [bit,alt_mul,mul_alt,alt_add]
      rw [bit] at g
      exact ((ih ht.le le_rfl (by omega : i < n)).alt.add g).mono
        (by simp [cost];linarith)

theorem anti_edge (ht : 0 < t) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hi : i < n) (hj : j+1 < n) :
    Bound (charge t r n * (bit n i * edge n j) + (bit n i * edge n j) * charge t r n)
      (cost t i + cost t j + cost t (j+1)) := by
  have a := ((anti_bit ht hr hrt hi).right j).right (j+1)
  have b := (((anti_bit ht hr hrt (show j < n by omega)).left i).right (j+1)).neg
  have c := ((anti_bit ht hr hrt hj).left j).left i
  convert (a.add b).add c using 1
  rw [edge]
  noncomm_ring

theorem expectation {A C : Mat n} {u : Cube n → ℝ}
    (hs : Cᵀ = C) (hu : Good C u s) (hb : Bound (C * A + A * C) c) :
    2 * s * (u ⬝ᵥ (A *ᵥ u)) ≤ c := by
  have q := hb u u
  rw [add_mulVec,dotProduct_add,← mulVec_mulVec,← mulVec_mulVec,
    symm_dot hs,hu.eig,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hu.unit] at q
  linarith only [q]

end
end Theory.KitaevCut.Propagation
