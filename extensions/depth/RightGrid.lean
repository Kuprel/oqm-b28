import DepthCut
import DepthRows

/-! Keep the right block on its integer grid as well. A small shift toward one
stays in the same cell, so the ordinary affine row test can use a larger slope. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count
open Window Pack
noncomputable section

def towardOne (y : ℝ) := (800*y+1)/801

theorem same_cell (k : ℕ) (hk : k ≤ 800) :
    cell 200 (towardOne (k/800)) = cell 200 (k/800) := by
  have lo : (↑(k/4 : ℕ) : ℝ)*4 ≤ k := by exact_mod_cast (by omega : k/4*4 ≤ k)
  have hi : (k:ℝ) ≤ (↑(k/4 : ℕ) : ℝ)*4 + 3 := by exact_mod_cast (by omega : k ≤ k/4*4 + 3)
  have le : (k:ℝ) ≤ 800 := by exact_mod_cast hk
  rw [cell_count, cell]
  have h : ⌊(↑(200:ℕ):ℝ) * towardOne (k/800)⌋₊ = k/4 := by
    unfold towardOne
    push_cast
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (k/4)]
  rw [h]

theorem right_grid {s B b : ℕ} (x : ℕ) :
    ∃ k : ℕ, k ≤ 800 ∧ blkD s B (b:ℤ) x = (k:ℝ)/800 := by
  by_cases hb : b < B
  · obtain ⟨k,h,e⟩ := count_existsD (s := s) hb x
    exact ⟨k,by omega,e⟩
  · refine ⟨0, by norm_num, ?_⟩
    rw [blkD, ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num

def DepthSpec.sharper (S : DepthSpec) : DepthSpec := { S with E := S.E*(801/800) }

theorem DepthSpec.bound_grid {S : DepthSpec} {VC U A B : Code}
    (rows : ∀ k < 801, S.sharper.rowOK U A B k = true)
    (cells : ∀ k < 801, ∀ q < 200, DepthSpec.cellOK VC A B k q = true)
    (en : 0 ≤ (S.E:ℝ)) (fac : 0 ≤ (S.factor:ℝ)) {k : ℕ} (hk : k < 801)
    {y : ℝ} (hy : ∃ i : ℕ, i ≤ 800 ∧ y = (i:ℝ)/800) :
    val (dig (VC (cell 200 y)) (cell 200 (k/800))) * (S.factor:ℝ) ≤
    S.P.s (k/800)^2 * ((S.E:ℝ)*(1-y) - S.w - S.d*(800-((k:ℝ)+1)/2)) - S.loss U k := by
  obtain ⟨i, hi, rfl⟩ := hy
  have ih : (i:ℝ) ≤ 800 := by exact_mod_cast hi
  have h : 0 ≤ (S.sharper.E:ℝ) := by simp only [sharper]; push_cast; positivity
  have a := DepthSpec.bound rows cells h fac hk (y := towardOne (i/800)) (by unfold towardOne; linarith)
  have e : (S.sharper.E:ℝ)*(1-towardOne (i/800)) = (S.E:ℝ)*(1-(i:ℝ)/800) := by
    simp only [sharper, towardOne]
    push_cast
    ring
  rw [same_cell i hi, e] at a
  exact a

end
end Theory.KitaevCut.Count
