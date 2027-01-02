import BulkEnergy

/-! Bound a local anticommutator by the square of the sum of its odd translates. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
theorem ward_sum {A : Register (n+1)} (h : Admissible A) (α : ℝ) (d : ℕ) :
    mean α (bracket (block (n+d) α) (total A d)) =
    ((d:ℝ)+1)*mean α (bracket (block n α) A) := by
  have s : bracket (block (n+d) α) (total A d) =
      ∑ i ∈ Finset.range (d+1), bracket (block (n+d) α) (move σz A d i) := by
    simp only [bracket,total,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [s,map_sum]
  simp only [bracket_move h,mean_move,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem square_trial (Q V : Register (m+1)) (hQ : Qᴴ = Q) (hV : Vᴴ = V) (α t : ℝ) :
    t * mean α (bracket Q V) ≤ mean α (Q*Q) + t^2 * mean α (V*V) := by
  have h := (law α m).positive (square_nonneg (show (Q - t • V)ᴴ = Q - t • V by
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hQ,hV]))
  have k : (Q - t • V) * (Q - t • V) =
      Q * Q + t^2 • (V * V) - t • bracket Q V := by
    simp only [bracket,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc]
    module
  rw [k,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact sub_nonneg.mp h

/-- An upper bound on the square of the translated sum can be supplied separately.
The allowance at the ends is independent of the number of translates. -/
theorem ward_trial {A : Register (n+1)} (h : Admissible A) (ha : α ∈ Icc (0:ℝ) (1/2))
    {c b : ℝ} (hs : ∀ d : ℕ,
      mean α (total A d * total A d) ≤ ((d:ℝ)+1)*c + b) (t : ℝ) :
    t * mean α (bracket (block n α) A) ≤ 2*densityE α + t^2*c := by
  by_contra! p
  let z := t * mean α (bracket (block n α) A)
  obtain ⟨d,hd⟩ := exists_nat_gt
    ((mean α (lineSq 1 α) + 2*n*densityE α + t^2*(2*c+b) - 2*z) /
    (z - (2*densityE α + t^2*c)))
  rw [div_lt_iff₀ (sub_pos.mpr p)] at hd
  have u := square_trial _ _ (block_herm (n+(d+1)) α) (total_herm h (d+1)) α t
  rw [ward_sum h] at u
  have v := mul_le_mul_of_nonneg_left (hs (d+1)) (sq_nonneg t)
  have w : mean α (block (n+(d+1)) α * block (n+(d+1)) α) =
      mean α (lineSq 1 α) + 2*((n+d:ℕ):ℝ)*densityE α := open_value (n+d) ha
  rw [w] at u
  unfold z at hd
  push_cast at v u
  linarith only [u,hd,v]

theorem quadratic {z e c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, t*z ≤ e + t^2*c) : z^2 ≤ 4*e*c := by
  rcases hc.eq_or_lt with h₀|h₀
  · subst c
    have : z = 0 := by
      by_contra hz
      have w := h ((e+1)/z)
      rw [div_mul_cancel₀ _ hz,mul_zero,add_zero] at w
      linarith
    rw [this]
    simp
  · have w := h (z/(2*c))
    field_simp at w
    linarith

theorem ward {A : Register (n+1)} (h : Admissible A) (ha : α ∈ Icc (0:ℝ) (1/2))
    {c b : ℝ} (hc : 0 ≤ c) (hs : ∀ d : ℕ,
      mean α (total A d * total A d) ≤ ((d:ℝ)+1)*c + b) :
    mean α (bracket (block n α) A)^2 ≤ 8*densityE α*c := by
  convert quadratic hc (ward_trial h ha hs) using 1
  ring

theorem ward_rate {A : Register (n+1)} (h : Admissible A) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    mean α (bracket (block n α) A)^2 ≤ 8*densityE α*rate A := by
  refine ward h ha (b := 0) (by unfold rate; positivity) fun d => ?_
  simpa only [map_smul,smul_eq_mul,mean_one,mul_one,add_zero,Nat.cast_add,Nat.cast_one]
    using mean_mono α (total_square_le h d)

theorem ward_zero {A : Register (n+1)} (h : Admissible A) (ha : α ∈ Icc (0:ℝ) (1/2))
    (hz : densityE α = 0) : mean α (bracket (block n α) A) = 0 := by
  have u := ward_rate h ha
  rw [hz,mul_zero,zero_mul] at u
  exact sq_eq_zero_iff.mp (le_antisymm u (sq_nonneg _))

end
end Theory.KitaevBlock.Bulk
