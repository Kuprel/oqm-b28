import LocusGap

/-!
# The single-transition problem is equivalent to a gap condition on integer lists
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


def Subquadratic : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∃ n ≥ k, Thin n d

theorem eventually_wide
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ k : ℕ, ∀ n ≥ k, ¬ Thin n d := by
  obtain ⟨a,b,_,hab,_,_,k,hk⟩ := hole hp h
  have ht := sub_pos.mpr hab
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(b-a))
  have hd₀ : 0 < d := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 1/(b-a)).trans hd)
  have hx := (div_lt_iff₀ (by positivity : (0:ℝ)<d)).mpr
    (show 1 < (b-a)*d by rw [mul_comm]; exact (div_lt_iff₀ ht).mp hd)
  refine ⟨d,hd₀,k+1,fun n hn hth => ?_⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hk n (by omega)
  have he := (narrow_iff (by omega : 0 < n) hd₀ hij).mp (hth i j hij)
  linarith only [hx,he,hi,hj]

theorem single_iff
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Subquadratic := by
  constructor
  · intro h d hd k
    obtain ⟨l,hl⟩ := eventually_thin hp h hd
    exact ⟨max k l,le_max_left _ _,hl _ (le_max_right _ _)⟩
  · intro h
    by_contra hno
    obtain ⟨d,hd,k,hk⟩ := eventually_wide hp hno
    obtain ⟨n,hn,ht⟩ := h d hd k
    exact hk n hn ht

theorem single_of_linear
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (C : ℕ)
    (h : ∀ k : ℕ, ∃ n ≥ k, ∀ i j, Consecutive n i j → j-i ≤ C*n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff hp).mpr
  intro d hd k
  obtain ⟨n,hn,hw⟩ := h (max k (d*C))
  refine ⟨n,le_trans (le_max_left _ _) hn,fun i j hij => ?_⟩
  apply le_trans (Nat.mul_le_mul_left d (hw i j hij))
  rw [← Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_right n (le_trans (le_max_right _ _) hn))
  unfold size
  omega

end
end Theory.KitaevCut.Locus
