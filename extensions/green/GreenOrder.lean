import GreenRing

/-!
# Two finite Green matrices suffice to compare normalized energies

If the comparison holds at arbitrarily large sizes, the bound passes
to the density. A constant factor independent of size is harmless.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Green
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing
noncomputable section

variable {n : ℕ} {α β p C : ℝ} {G H P : Mat n} {v : Vec n}

/-- A common matrix on the right allows averaging over a symmetry
    group. No simplicity, invariance of a chosen state, or group
    action on the entire Hilbert space is needed. -/
structure Source (P : Mat n) : Prop where
  symmetric : Pᵀ = P
  positive : ∀ i j, 0 ≤ P i j
  atRef : 0 < P (ref n) (ref n)

theorem Source.id (n : ℕ) : Source (1 : Mat n) := by
  refine ⟨transpose_one, ?_, by simp⟩
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem Source.pair (p : Source P) {u : Vec n} (hu : State α u) (hv : State β v) :
    0 < u ⬝ᵥ (P *ᵥ v) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_pos'
  · exact fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hu.positive i) (p.positive i j)) (hv.positive j)
  refine ⟨ref n, Finset.mem_univ _, Finset.sum_pos' ?_ ?_⟩
  · exact fun j _ => mul_nonneg (mul_nonneg (hu.positive _) (p.positive _ j)) (hv.positive j)
  exact ⟨ref n, Finset.mem_univ _, mul_pos (mul_pos hu.atRef p.atRef) hv.atRef⟩

structure Resolvent (α : ℝ) (P G : Mat n) : Prop where
  symmetric : Gᵀ = G
  left : ∀ u : Vec n, Supported u → G *ᵥ (op α n *ᵥ u) = P *ᵥ u

theorem Resolvent.action (g : Resolvent α P G) (hv : State α v)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) : G *ᵥ v = (scaled α n)⁻¹ • (P *ᵥ v) := by
  have h := g.left v hv.support
  rw [hv.eigen,mulVec_smul] at h
  exact (inv_smul_eq_iff₀ (scaled_pos ha n).ne').mpr h.symm |>.symm

def Dominates (G H : Mat n) (C : ℝ) : Prop :=
  ∀ i j, negative i → negative j → G i j ≤ C * H i j

theorem Dominates.pair (h : Dominates G H C) {u : Vec n} (hu : State α u) (hv : State β v) :
    u ⬝ᵥ (G *ᵥ v) ≤ C * (u ⬝ᵥ (H *ᵥ v)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : negative i
  · by_cases hj : negative j
    · have h₁ := mul_le_mul_of_nonneg_left (h i j hi hj) (hu.positive i)
      exact (mul_le_mul_of_nonneg_right h₁ (hv.positive j)).trans_eq (by ring)
    simp [hv.support j hj]
  simp [hu.support i hi]

theorem finite (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (p : Source P) (g : Resolvent α P G) (k : Resolvent β P H) (h : Dominates G H C) :
    scaled β n ≤ C * scaled α n := by
  obtain ⟨u,hu⟩ := state ha n
  obtain ⟨w,hw⟩ := state hb n
  have q := h.pair hu hw
  rw [dotProduct_mulVec, ← mulVec_transpose, g.symmetric, g.action hu ha, k.action hw hb,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← p.symmetric, mulVec_transpose, ← dotProduct_mulVec, p.symmetric] at q
  have y := le_of_mul_le_mul_right q (p.pair hu hw)
  have h₁ := scaled_pos ha n
  have h₂ := scaled_pos hb n
  field_simp at y
  linarith

def Along (α β C : ℝ) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∃ P G H : Mat n, Source P ∧ Resolvent α P G ∧ Resolvent β P H ∧ Dominates G H C

theorem Along.density (h : Along α β C) (hc : 0 ≤ C)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) :
    α^2 * densityE β ≤ C * β^2 * densityE α := by
  by_contra! hn
  let d := α^2 * densityE β - C * β^2 * densityE α
  have hd : 0 < d := sub_pos.mpr hn
  obtain ⟨m,hm⟩ := exists_nat_gt (9*(α^2 + C*β^2)/d)
  obtain ⟨n,hn',P,G,H,s,g,k,dom⟩ := h m
  have bad : 9*(α^2 + C*β^2) < ((n+3:ℕ):ℝ)*d :=
    (div_lt_iff₀ hd).mp (hm.trans_le (by exact_mod_cast show m ≤ n+3 by omega))
  have hq := finite ha hb s g k dom
  have ha' := ha.1
  have hb' := hb.1
  unfold scaled at hq
  field_simp at hq
  have f := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).2
  have p' := (abs_le.mp (ring_error (Ioo_subset_Icc_self hb) n)).1
  unfold d at bad
  linarith only [bad,hq,mul_le_mul_of_nonneg_left f (show 0 ≤ C*β^2 by positivity),
      mul_le_mul_of_nonneg_left p' (sq_nonneg α)]

def Comparison : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1/2 → ∃ C : ℝ, 0 ≤ C ∧ Along α β C

theorem interval (h : Comparison)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p)
    {β : ℝ} (hb : β ∈ Icc p (1/2:ℝ)) : densityE β = 0 := by
  rcases hb.2.eq_or_lt with rfl|he
  · exact density_half
  rcases hb.1.eq_or_lt with rfl|ht
  · exact hp.1.2
  obtain ⟨C,hc,h'⟩ := h p β hpos ht he
  have hβ : β ∈ Ioo (0:ℝ) (1/2) := ⟨hpos.trans ht,he⟩
  have hz := h'.density hc ⟨hpos,ht.trans he⟩ hβ
  rw [hp.1.2,mul_zero] at hz
  exact le_antisymm (nonpos_of_mul_nonpos_right hz (by positivity))
    (density_nonneg (Ioo_subset_Icc_self hβ))

end
end Theory.KitaevPauli.Ring.Green
