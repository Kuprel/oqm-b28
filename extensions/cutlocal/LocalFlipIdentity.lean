import OccupSplit

/-!
# A telescoping formula for signed neighboring flips
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.LocalFlip
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Occup
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def firstFlip (u : Cube n → ℝ) : ℝ := u ⬝ᵥ (T n *ᵥ u)

theorem firstFlip_pos {u : Cube n → ℝ} (hu : ∀ x, 0 < u x) : 0 < firstFlip u := by
  have h := gap_lt hu
  rw [gap] at h
  unfold firstFlip;linarith

theorem firstFlip_eq (u : Cube (n+1) → ℝ) :
    firstFlip u = 2 * (kept u ⬝ᵥ added u) := split_flip (ι := Cube n) u

def increase (u : Cube (n+1) → ℝ) : ℝ :=
  firstFlip (kept u) + firstFlip (added u) - firstFlip u

noncomputable def term : ∀ n, (Cube n → ℝ) → ℕ → ℝ
  | 0, _, _ => 0
  | _+1, u, 0 => increase u
  | n+1, u, j+1 => term n (kept u) j - term n (added u) j

def total (u : Cube n → ℝ) := ∑ j ∈ range n, term n u j

theorem total_step (u : Cube (n+1) → ℝ) :
    total u = total (kept u) - total (added u) + increase u := by
  rw [total,sum_range_succ']
  simp only [term,sum_sub_distrib,total]

theorem energy (u : Cube n → ℝ) :
    -(u ⬝ᵥ (D 0 n *ᵥ u)) = firstFlip u + total u := by
  induction n with
  | zero => simp [firstFlip,total,T,D,neg_mulVec]
  | succ n ih =>
    have e : u ⬝ᵥ (D 0 (n+1) *ᵥ u) =
        kept u ⬝ᵥ (D 0 n *ᵥ kept u) - added u ⬝ᵥ (D 0 n *ᵥ added u) -
        2*firstFlip (added u) := base_split (D 0 n) (T n) u
    rw [e,total_step,increase]
    linarith [ih (kept u),ih (added u)]

theorem pairing_eq {u : Cube n → ℝ} (hu : Good (D t n) u s) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) = s + firstFlip u + total u := by
  have h := congrArg (fun x => u ⬝ᵥ x) hu.eig
  rw [affine t 0,sub_zero,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,hu.unit] at h
  linarith [energy u]

theorem pairing_pos {u : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0)
    (h : 0 ≤ total u) : 0 < u ⬝ᵥ (direction n *ᵥ u) := by
  have f := firstFlip_pos (hu.pos (site ht n).neg (site ht n).conn)
  have e := pairing_eq hu
  exact pos_of_mul_pos_right (show 0 < t * (u ⬝ᵥ (direction n *ᵥ u)) by linarith) ht.le

end
end Theory.KitaevCut.LocalFlip
