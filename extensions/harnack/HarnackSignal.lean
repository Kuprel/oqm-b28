import HarnackPair
import PropagationGap

/-!
# Moving an unpaired flip

Each step costs the same factor, even when the starting position and
the total number of bits vary.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def reading (t : ℝ) (n i : ℕ) : ℝ :=
  signed t t n * (state t t n ⬝ᵥ (bit (n+1) i *ᵥ state t t n))

theorem ratio_one (ht : 0 < t) : 1 ≤ ratio t := by
  unfold ratio
  nlinarith only [radius_two ht,sq_nonneg (radius t - 1)]

theorem ratio_pos (ht : 0 < t) : 0 < ratio t := zero_lt_one.trans_le (ratio_one ht)

theorem state_arm (ht : 0 < t) (n : ℕ) : Good (arm t (n+1)) (state t t n) (signed t t n) := by
  rw [← insert_end ht];exact state_good ht ht.le n

theorem reading_zero (ht : 0 < t) (n : ℕ) : reading t n 0 = deficit t t n := by
  rw [reading,bit_first,deficit_eq ht ht.le]

theorem reading_end (ht : 0 < t) (n : ℕ) : reading t n (n+1) = signed t t n := by
  rw [reading,bit_last le_rfl,one_mulVec,(state_arm ht n).unit,mul_one]

theorem reading_nn (ht : 0 < t) (n i : ℕ) : 0 ≤ reading t n i := by
  have h : 0 ≤ state t t n := (state_arm ht n).nonneg
  exact mul_nonneg (signed_pos ht ht.le n).le (dotProduct_nonneg_of_nonneg h (bit_pos h i))

theorem move (ht : 0 < t) (h : Good (arm t n) u s) (i : ℕ) :
    bit n (i+1) *ᵥ u ≤ ratio t • (bit n i *ᵥ u) ∧
    bit n i *ᵥ u ≤ ratio t • (bit n (i+1) *ᵥ u) := by
  have he : Entries (bit n i) := bit_nonneg n i
  have a := he.action (adjacent ht h i)
  have b := he.action (adjacent_reverse ht h i)
  rw [mulVec_mulVec,bit_edge,mulVec_smul] at a
  rw [mulVec_smul,mulVec_mulVec,bit_edge] at b
  exact ⟨a,b⟩

theorem at_distance (ht : 0 < t) (h : Good (arm t n) u s) (i m : ℕ) :
    bit n (i+m) *ᵥ u ≤ (ratio t ^ m) • (bit n i *ᵥ u) ∧
    bit n i *ᵥ u ≤ (ratio t ^ m) • (bit n (i+m) *ᵥ u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have g := move ht h (i+m)
    have k := ratio_pos ht
    have l := g.1.trans (smul_le_smul_of_nonneg_left ih.1 k.le)
    have r := ih.2.trans (smul_le_smul_of_nonneg_left g.2 (pow_nonneg k.le m))
    rw [smul_smul,← pow_succ'] at l
    rw [smul_smul,← pow_succ] at r
    exact ⟨l,r⟩

theorem reading_le (ht : 0 < t) (n i : ℕ) :
    reading t n i ≤ ratio t ^ i * deficit t t n ∧
    deficit t t n ≤ ratio t ^ i * reading t n i := by
  have h := state_arm ht n
  have p := at_distance ht h 0 i
  rw [Nat.zero_add] at p
  have e : 0 ≤ state t t n := h.nonneg
  have a := dotProduct_le_dotProduct_of_nonneg_left p.1 e
  have b := dotProduct_le_dotProduct_of_nonneg_left p.2 e
  rw [dotProduct_smul,smul_eq_mul] at a b
  rw [← reading_zero ht,reading,reading]
  have l := (signed_pos ht ht.le n).le
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a l,mul_le_mul_of_nonneg_left b l]

theorem deficit_lower (ht : 0 < t) (n : ℕ) :
    signed t t n ≤ ratio t ^ (n+1) * deficit t t n := by
  simpa only [reading_end ht n] using (reading_le ht n (n+1)).1

end
end Theory.KitaevCut.Harnack
