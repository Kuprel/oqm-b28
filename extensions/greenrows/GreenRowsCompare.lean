import GreenRowsLabels

/-!
# The comparison at all positive couplings from finite coefficient lists
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenRows
open Survival UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} [Fintype ι]

theorem compare_states {A B : Matrix ι ι ℝ} {u v : ι → ℝ}
    (ho : Nonempty ι) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (he : A *ᵥ u = a • u) (hf : B *ᵥ v = b • v)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, A i j ≤ B i j) : a ≤ b := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => u j / v j)
    Finset.univ_nonempty
  let r := u i / v i
  have hr : r * v i = u i := div_mul_cancel₀ _ (hv i).ne'
  have hs (j : ι) : u j ≤ r * v j := (div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ j))
  apply le_of_mul_le_mul_right _ (hu i)
  calc
    a * u i = (A *ᵥ u) i := by rw [he,Pi.smul_apply,smul_eq_mul]
    _ ≤ r * (B *ᵥ v) i := by
      rw [mulVec,mulVec,dotProduct,dotProduct,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      exact ((mul_le_mul_of_nonneg_right (h i j) (hu j).le).trans
        (mul_le_mul_of_nonneg_left (hs j) (hB i j))).trans_eq (mul_left_comm _ _ _)
    _ = b * u i := by rw [hf,Pi.smul_apply,smul_eq_mul,mul_left_comm,hr]

theorem level_pos (n : ℕ) (ha : α ∈ Ioo (0:ℝ) (1/2)) : 0 < level n α :=
  div_pos (mul_pos (count_pos n) (energy_pos (by omega) ha (ring_ground α n)))
    (by have := ha.1; positivity)

variable [DecidableEq ι] {label : Config n → ι} {Z V : Matrix ι ι ℝ}
variable {C : ℕ → Matrix ι ι ℝ} {P : ℕ → ℝ}

theorem Rows.compare (h : Rows label Z V) (hc : Table Z V m C P)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) :
    level n β ≤ level n α := by
  obtain ⟨u,hu,he⟩ := h.inverse_state hc ha
  obtain ⟨v,hv,hf⟩ := h.inverse_state hc hb
  have hy : 0 < arg n β := mul_pos (count_pos n) (parameter_pos hb)
  have hxy : arg n β ≤ arg n α := mul_le_mul_of_nonneg_left (parameter_order ha hab)
    (count_pos n).le
  exact (inv_le_inv₀ (level_pos _ ha) (level_pos _ hb)).mp
    (compare_states (Nonempty.map label inferInstance) hu hv he hf
      (fun i j => hc.nonneg hy j i) (fun i j => hc.order hy hxy j i))

def Valid (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (label : Config n → ι) (Z V : Matrix ι ι ℝ) (m : ℕ)
    (C : ℕ → Matrix ι ι ℝ) (P : ℕ → ℝ),
    Rows label Z V ∧ Table Z V m C P

theorem Valid.ring (h : Valid n) (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
    α^2 * ringE β n ≤ β^2 * ringE α n := by
  obtain ⟨ι,fi,de,label,Z,V,m,C,P,hL,hC⟩ := h
  have hle := hL.compare hC ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
  have hp := ha.trans hab
  rw [level,level,div_le_div_iff₀ (by positivity) (by positivity)] at hle
  apply le_of_mul_le_mul_left _ (show 0 < 2 * count n by have := count_pos n; positivity)
  linarith only [hle]

end
end Theory.KitaevPauli.Ring.GreenRows
