import EndpointStep

/-!
# The envelope supplied by a single ratio at even length
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem ratio2_raw (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    ratio2 α n k =
      paths (parameter α) n (2*k+2) /
        (paths (parameter α) n (2*k) * factor (parameter α) n ^ 2) := by
  have h := factor_pos (parameter_pos ha).le n
  have h0 := paths_pos (parameter_pos ha).le n (2*k)
  rw [ratio2,mass,mass,pow_add]
  field_simp

theorem ratio2_increasing (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Monotone (ratio2 α n) := by
  apply monotone_nat_of_le_succ
  intro k
  have hf := factor_pos (parameter_pos ha).le n
  have h0 := paths_pos (parameter_pos ha).le n (2*k)
  have h1 := paths_pos (parameter_pos ha).le n (2*k+2)
  rw [ratio2_raw ha,ratio2_raw ha,show 2*(k+1)+2 = 2*k+4 by omega,
    show 2*(k+1)=2*k+2 by omega,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : paths (parameter α) n (2*k+2)^2 ≤
      paths (parameter α) n (2*k)*paths (parameter α) n (2*k+4) :=
    even_logconvex (kernel_symm _ _) k
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (factor (parameter α) n))]

theorem ratio2_upper (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    ratio2 α n k ≤ root α n ^ 2 := by
  obtain ⟨u,hu,he⟩ := eigen ha n
  have hf := factor_pos (parameter_pos ha).le n
  have h0 := paths_pos (parameter_pos ha).le n (2*k)
  have hb := even_upper hu (kernel_nonneg (parameter_pos ha).le n) (kernel_symm _ _) he k
  rw [ratio2_raw ha,div_le_iff₀ (by positivity)]
  exact hb.trans_eq (by rw [mul_pow]; unfold paths; ring)

theorem ratio2_lower (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    root α n ^ (2*k) ≤ 2^(n+3) * ratio2 α n k ^ k := by
  refine (mass_bounds ha n (2*k)).1.trans ?_
  induction k with
  | zero => simpa using (mass_bounds ha n 0).2
  | succ k ih =>
    have hp := mass_positive ha n (2*k)
    have h := ratio2_increasing ha n (Nat.le_succ k)
    have hu := pow_le_pow_left₀ (ratio2_pos ha n k).le h k
    have he := ih.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    have h1 : mass α n (2*k+2) ≤ ratio2 α n (k+1) * mass α n (2*k) :=
      (div_le_iff₀ hp).mp h
    rw [show 2*(k+1)=2*k+2 by omega,pow_succ]
    exact h1.trans ((mul_le_mul_of_nonneg_left he (ratio2_pos ha n _).le).trans_eq (by ring))

theorem ratio2_envelope (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    root α n ^ (2*k) ≤ 2^(n+3) * ratio2 α n k ^ k ∧
    ratio2 α n k ≤ root α n ^ 2 :=
  ⟨ratio2_lower ha n k,ratio2_upper ha n k⟩

end
end Theory.KitaevPauli.Ring.Endpoint
