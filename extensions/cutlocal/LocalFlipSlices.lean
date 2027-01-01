import LocalFlipIdentity

/-!
# The neighboring-flip contribution on a fixed suffix
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.LocalFlip
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Occup
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def product (v : Cube (k+1+1) → ℝ) (x : Cube k) : ℝ :=
  (kept (kept v) x - added (added v) x) * (added (kept v) x - kept (added v) x)

theorem increase_pair (v : Cube (k+1+1) → ℝ) :
    increase v = ∑ x, 2 * product v x := by
  have h : kept v ⬝ᵥ added v = kept (kept v) ⬝ᵥ kept (added v) +
      added (kept v) ⬝ᵥ added (added v) := dot_sum (kept v) (added v)
  rw [increase,firstFlip_eq,firstFlip_eq,firstFlip_eq,h]
  unfold dotProduct
  rw [← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold product;ring

theorem increase_last (v : Cube 1 → ℝ) :
    increase v = ∑ x, (kept v x - added v x)^2 := by
  rw [← gap_step,gap,norm_split,increase]
  simp [firstFlip,T]

def localRow : ∀ k, (Cube (k+1) → ℝ) → Cube (k-1) → ℝ
  | 0, v, x => (kept v x - added v x)^2
  | k+1, v, x => 2 * product (k := k) v x

theorem sum_localRow (k : ℕ) (v : Cube (k+1) → ℝ) :
    increase v = ∑ x, localRow k v x := by
  cases k with
  | zero => exact increase_last v
  | succ k => exact increase_pair v

/-- Skip the first j bits with alternating sign, then evaluate the two-bit expression. -/
noncomputable def slice (k : ℕ) : ∀ j, (Cube (k+1+j) → ℝ) → Cube (k-1) → ℝ
  | 0, v => localRow k v
  | j+1, v => fun x => slice k j (kept v) x - slice k j (added v) x

theorem term_sum (k j : ℕ) (v : Cube (k+1+j) → ℝ) :
    term (k+1+j) v j = ∑ x, slice k j v x := by
  induction j with
  | zero => exact sum_localRow k v
  | succ j ih =>
    change term (k+1+j) (kept v) j - term (k+1+j) (added v) j =
      ∑ x, (slice k j (kept v) x - slice k j (added v) x)
    rw [ih,ih,sum_sub_distrib]

end
end Theory.KitaevCut.LocalFlip
