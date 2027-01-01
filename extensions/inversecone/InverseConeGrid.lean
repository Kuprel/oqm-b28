import InverseConeObstruction

/-!
# Rational probe points inside one positive interval
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

/-- Start just to the right of grid index `j`, with denominator `m`. -/
def point (m j i : ℕ) : ℝ := ((j:ℝ)+i+1)/m

def segment (p : ℝ) (m j k : ℕ) : Prop :=
  p < point m j 0 ∧ point m j (k-1) < 1/2

def harmonicSum (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, 1/((i:ℝ)+1)

theorem grows : Tendsto harmonicSum atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

theorem point_mono (hm : 0 < m) (j : ℕ) : Monotone (point m j) := by
  intro i l h
  have h' : (i:ℝ) ≤ l := by exact_mod_cast h
  unfold point
  exact div_le_div_of_nonneg_right (by linarith only [h']) (by positivity)

theorem grid_start (hm : 0 < m) (α : ℝ) : α < point m ⌊(m:ℝ)*α⌋₊ 0 := by
  rw [point,lt_div_iff₀ (by positivity : 0 < (m:ℝ))]
  simpa [mul_comm α] using Nat.lt_floor_add_one ((m:ℝ)*α)

theorem grid_shift (hm : 0 < m) (ha : 0 < α) (i : ℕ) :
    (point m ⌊(m:ℝ)*α⌋₊ i - α) * (m:ℝ) ≤ (i:ℝ)+1 := by
  have h : 0 < (m:ℝ) := by positivity
  rw [point,sub_mul,div_mul_cancel₀ _ h.ne']
  linarith only [Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*α)]

theorem grid_end (ht : α < t) (ha : 0 < α) (hk : 0 < k) :
    ∃ l : ℕ, ∀ m ≥ l, 0 < m ∧ point m ⌊(m:ℝ)*α⌋₊ (k-1) < t := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((k:ℝ)/(t-α))
  refine ⟨l+1,fun m hm => ?_⟩
  have hm' : 0 < m := by omega
  have h : (l:ℝ) ≤ m := by exact_mod_cast show l ≤ m by omega
  have e := (div_lt_iff₀ (sub_pos.mpr ht)).mp (hl.trans_le h)
  have w := grid_shift hm' ha (k-1)
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at w
  refine ⟨hm',lt_of_mul_lt_mul_right ?_ (Nat.cast_nonneg m : (0:ℝ) ≤ m)⟩
  linarith only [w,e]

theorem density_floor (ha : 0 < a) (hb : b < 1/2)
    (hle : a ≤ b) (he : ∀ β ∈ Icc a b, 0 < densityE β) :
    ∃ d : ℝ, 0 < d ∧ ∀ β ∈ Icc a b, d ≤ densityE β := by
  have sub : Icc a b ⊆ Icc 0 (1/2 : ℝ) :=
    fun _ h => ⟨ha.le.trans h.1,h.2.trans hb.le⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hle) (density_continuous.mono sub)
  exact ⟨densityE x,he x hx,fun _ h => hmin h⟩

end
end Theory.KitaevPauli.Ring.InverseCone
