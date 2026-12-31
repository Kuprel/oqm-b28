import HarnackSwitch

/-!
# Uniform Harnack inequality for adjacent flips
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

theorem Order.flip (h : Order A B) (hF : Entries F) : Order (F*A*F) (F*B*F) := by
  intro i j
  refine Finset.sum_le_sum fun k _ => ?_
  change (F*A) i k * F k j ≤ (F*B) i k * F k j
  refine mul_le_mul_of_nonneg_right ?_ (hF k j)
  refine Finset.sum_le_sum fun l _ => ?_
  exact mul_le_mul_of_nonneg_left (h l k) (hF i l)

theorem delta_pair (h : F*G = G*F) (A : Mat n) :
    delta (F*G) A = F * delta G A * F + delta F A := by
  have e : F*(G*A*G)*F = (F*G)*A*(F*G) := by
    calc
      _ = (F*G)*A*(G*F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h]
  rw [delta,delta,delta,mul_sub,sub_mul,e];abel

theorem bump_conj (t : ℝ) (n i j : ℕ) : bit n i * bump t n j * bit n i = bump t n j := by
  have l : bit n i * bump t n j = bump t n j * bit n i := by
    rw [bump,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      mul_one,one_mul,bit_pair]
  rw [l,Matrix.mul_assoc,bit_sq,mul_one]

theorem pair_change (ht : 0 < t) (s : ℝ) (n i : ℕ) :
    Order (edge n i * generator t s n * edge n i)
      (Envelope t (generator t s n) (edge n (i+1)) (edge n (i+2))) := by
  have k := (single_change ht s n (i+1)).flip (show Entries (bit n i) from bit_nonneg _ _)
  rw [bump_conj] at k
  have e : delta (edge n i) (generator t s n) =
      bit n i * delta (bit n (i+1)) (generator t s n) * bit n i +
      delta (bit n i) (generator t s n) := delta_pair (bits_comm n i (i+1)) _
  intro x y
  have h := add_le_add (k x y) (single_change ht s n i x y)
  rw [← Matrix.add_apply,e.symm] at h
  simp only [delta,Matrix.sub_apply,bump,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Envelope,shift] at h ⊢
  linarith only [h]

theorem generator_ground {s : ℝ} (h : arm t n *ᵥ u = s • u) :
    generator t (s^2) n *ᵥ u = 0 := by
  rw [generator,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,h,mulVec_smul,h,
    smul_smul,← sq,sub_self]

theorem adjacent (ht : 0 < t) (h : Good (arm t n) u s) (i : ℕ) :
    edge n i *ᵥ u ≤ ratio t • u := by
  have g := generator_ground h.eig
  exact (directional ht (m := n) (edge n) (fun _ hi => edge_last hi)
    (edge_nonneg n) (edge_sq n) (edge_minor ht (s^2) n)
    (fun j _ => pair_change ht _ n j) (arm_positive ht h) g i).2

theorem adjacent_reverse (ht : 0 < t) (h : Good (arm t n) u s) (i : ℕ) :
    u ≤ ratio t • (edge n i *ᵥ u) := by
  have k := Entries.action (show Entries (edge n i) from edge_nonneg _ _) (adjacent ht h i)
  rwa [mulVec_mulVec,edge_sq,one_mulVec,mulVec_smul] at k

end
end Theory.KitaevCut.Harnack
