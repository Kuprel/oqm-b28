import AxesProduct

/-!
# From the integer tests to strict increase along one family of rescalings
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Axes
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

variable {σ : Type} [Fintype σ]
  {S : Finset (σ → ℕ)} {A B : (σ → ℕ) → ℝ}
  {ω : σ → ℕ} {X : σ → ℝ}
variable [DecidableEq σ]

/-- All inequalities concern finite lists of coefficients. In the last
field only sums of exponents from the two layers can contribute. -/
structure Ranked (S : Finset (σ → ℕ)) (ω : σ → ℕ)
    (A B : (σ → ℕ) → ℝ) (m : ℕ) : Prop where
  num : ∀ u ∈ S, 0 ≤ A u
  den : ∀ u ∈ S, 0 ≤ B u
  filled : ∀ r ≤ m, ∃ u ∈ layer S ω r, 0 < B u
  cutoff : ∀ u ∈ S, m < degree ω u → B u = 0
  beyond : ∃ u ∈ S, m < degree ω u ∧ 0 < A u
  comp : ∀ r < m, ∀ w, 0 ≤ compareAt S ω A B r (r+1) w

theorem Ranked.ladder (h : Ranked S ω A B m) (hX : ∀ i, 0 < X i) :
    Ladder (S.image (degree ω)) (piece S ω A X) (piece S ω B X) m where
  base := by
    obtain ⟨u,hu,_⟩ := h.filled 0 (Nat.zero_le _)
    exact mem_image.mpr ⟨u,mem_filter.mp hu⟩
  pos := fun r hr => piece_pos hX h.den (h.filled r hr)
  tail := by
    intro r _ hr
    apply sum_eq_zero
    intro u hu
    obtain ⟨hs,hd⟩ := mem_filter.mp hu
    rw [h.cutoff u hs (hd.symm ▸ hr),zero_mul]
  nonneg := fun r _ => piece_nonneg hX h.num ω r
  extra := by
    obtain ⟨u,hu,hdeg,hpos⟩ := h.beyond
    exact ⟨_,mem_image_of_mem (degree ω) hu,hdeg,
      piece_pos hX h.num ⟨u,mem_filter.mpr ⟨hu,rfl⟩,hpos⟩⟩
  adj := fun r hr => pair_product hX (h.comp r hr)

theorem Ranked.positive (h : Ranked S ω A B m) (hX : ∀ i, 0 < X i) :
    0 < value S B X := by
  obtain ⟨u,hu,hb⟩ := h.filled 0 (Nat.zero_le _)
  exact sum_pos' (fun v hv => mul_nonneg (h.den v hv) (monomial_pos hX v).le)
    ⟨u,(mem_filter.mp hu).1,mul_pos hb (monomial_pos hX u)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem scale_pos (ω : σ → ℕ) (hX : ∀ i, 0 < X i) (hz : 0 < z) :
    ∀ i, 0 < scale ω z X i :=
  fun i => mul_pos (hX i) (pow_pos hz _)

theorem Ranked.grow (h : Ranked S ω A B m) (hX : ∀ i, 0 < X i) (hz : 1 < z) :
    value S A X / value S B X < value S A (scale ω z X) / value S B (scale ω z X) := by
  rw [div_lt_div_iff₀ (h.positive hX)
    (h.positive (scale_pos ω hX (lt_trans zero_lt_one hz)))]
  have step := (h.ladder hX).up hz
  rw [parts,parts_scale,parts_scale,parts] at step
  exact step

end
end Theory.KitaevCut.Axes
