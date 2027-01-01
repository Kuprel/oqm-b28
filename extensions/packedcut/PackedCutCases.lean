import PackedCutResult
import PackedCutCase0
import PackedCutCase1
import PackedCutCase2
import PackedCutCase3
import PackedCutCase4
import PackedCutCase5
import PackedCutCase6
import PackedCutCase7
import PackedCutCase8
import PackedCutCase9
import PackedCutCase10

/-!
# Kernels of the signed cuts through 10 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem certificates (hn : n ≤ 10) : StrictTable n := by
  interval_cases n
  · exact checked_table check0
  · exact checked_table check1
  · exact checked_table check2
  · exact checked_table check3
  · exact checked_table check4
  · exact checked_table check5
  · exact checked_table check6
  · exact checked_table check7
  · exact checked_table check8
  · exact checked_table check9
  · exact checked_table check10

theorem unique_root (hn : n ≤ 10) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 :=
  (certificates hn).unique

theorem single_of_checked
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ s r a b : ℕ, ∃ w : Cube n → ℕ,
      checked n (2^n) s r a b w = true) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_columns hp
  intro N
  obtain ⟨n,hn,s,r,a,b,w,c⟩ := h N
  exact ⟨n,hn,.inl (checked_table c).oneColumn⟩

end
end Theory.KitaevCut.PackedCut
