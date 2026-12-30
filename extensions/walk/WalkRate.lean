import WalkRatio
import WalkNorm

/-!
# Explicit polynomial trials from the vacuum

No lower bound for a spectral gap is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

def blank (n : ℕ) : Cube n → ℝ := Pi.single (vac n) 1

def run (t : ℝ) (n m : ℕ) : Cube n → ℝ := step t n ^ m *ᵥ blank n

def rate (t : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)*(height t - level t n)

theorem rate_pos (ht : 0 < t) (n : ℕ) : 0 < rate t n := by
  apply mul_pos (by positivity)
  rw [height]
  linarith only [level_bound ht n,ht]

theorem step_eigen (ht : 0 < t) {u w : Cube n → ℝ} (hu : Good (arm t n) u s)
    (hw : arm t n *ᵥ w = s • w) :
    step t n *ᵥ w = rate t n • w := by
  rw [step,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,hw,mulVec_smul,hw,
    smul_smul,← sub_smul,rate,level,← signed_signal ht hu]
  congr 1
  field_simp

theorem run_bound (ht : 0 < t) (hn : 0 < n) (hk : 0 < k) :
    let v := run t n (k*n)
    0 < v ⬝ᵥ v ∧ (keep k * rate t n) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (step t n *ᵥ v) := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  obtain ⟨w,hw,h₁,h₂⟩ := seed ht hu
  apply power_bound hn hk (rate_pos ht n) (step_symm ht n) (step_pos ht) hw
    (step_eigen ht hu h₁) (x := blank n)
  · simp [blank]
  · simpa [blank] using h₂

theorem run_energy (ht : 0 < t) (hn : 0 < n) (hk : 0 < k) :
    let v := run t n (k*n)
    cost t v ≤ (level t n + height t / ((k:ℝ)+1)) * (v ⬝ᵥ v) := by
  intro v
  obtain ⟨hp,h⟩ := run_bound ht hn hk
  change (keep k * rate t n) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (step t n *ᵥ v) at h
  rw [step_form ht,rate,keep] at h
  have hz : 0 ≤ level t n := by unfold level; positivity
  have hu := mul_nonneg hz hp.le
  rw [cost,div_le_iff₀ (by positivity)]
  have hh : (0:ℝ) < (k:ℝ)+1 := by positivity
  field_simp at h ⊢
  linarith! only [h,hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu]

def normalize (v : Cube n → ℝ) : Cube n → ℝ := (√(v ⬝ᵥ v))⁻¹ • v

theorem unit {v : Cube n → ℝ} (h : 0 < v ⬝ᵥ v) :
    normalize v ⬝ᵥ normalize v = 1 := by
  rw [normalize,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem cost_normal {v : Cube n → ℝ} (h : 0 < v ⬝ᵥ v) (t : ℝ) :
    cost t (normalize v) = (v ⬝ᵥ v)⁻¹ * cost t v := by
  rw [normalize,cost,q_smul,inv_pow,Real.sq_sqrt h.le,mul_div_assoc,cost]

theorem error_bound (ht : 0 < t) (hn : 0 < n) (hk : 0 < k) :
    cost t (normalize (run t n (k*n))) ≤ level t n + height t / ((k:ℝ)+1) := by
  obtain ⟨hp,_⟩ := run_bound ht hn hk
  rw [cost_normal hp,inv_mul_le_iff₀ hp,mul_comm (_ ⬝ᵥ _) (level t n + _)]
  exact run_energy ht hn hk

end
end Theory.KitaevCut.Walk
