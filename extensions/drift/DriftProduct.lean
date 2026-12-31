import DriftExchange

/-!
# Bounded remainders at arbitrary positive coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem small_product (ht : 0 < t) (hu : Good (D t n) u s) (C : Mat n) :
    Tendsto (fun k => (centered n t s * step n t s ^ k) * places (step n t s) C k)
      atTop (𝓝 0) ∧
    Tendsto (fun k => places (step n t s) C k * (centered n t s * step n t s ^ k))
      atTop (𝓝 0) :=
  products (decay ht hu) (places_bound (step_limit ht hu) C)

theorem right_fixed (ht : 0 < t) (hu : Good (D t n) u s) :
    project u * step n t s = project u := by
  have h := step_limit ht hu
  apply tendsto_nhds_unique (h.mul_const (step n t s))
  simpa only [Function.comp_def,pow_succ] using h.comp (tendsto_add_atTop_nat 1)

theorem even_word (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => centered n t s * word n t s (2*k)) atTop (𝓝 (finish u)) := by
  have h := step_limit ht hu
  have h1 := ((h.mul_const (skew n)).sub (h.const_mul (skew n))).mul h
  obtain ⟨h2,h3⟩ := small_product ht hu (distinguished n t s)
  simp only [word_split ht s n]
  simpa only [finish,word,add_zero] using (h1.add h3).add h2

theorem word_limit (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => centered n t s * word n t s k) atTop (𝓝 (finish u)) := by
  apply join_halves (even_word ht hu)
  have h := ((even_word ht hu).mul_const (step n t s)).add
    (((even_step ht hu).const_mul (centered n t s)).mul_const (distinguished n t s))
  have h1 : finish u * step n t s = finish u := by
    rw [finish,Matrix.mul_assoc,right_fixed ht hu]
  rw [h1,killed hu,zero_mul,add_zero] at h
  simpa only [word,places_succ,Matrix.mul_add,Matrix.mul_assoc] using h

theorem small_end (ht : 0 < t) (hu : Good (D t n) u s) (E : Mat n) :
    Tendsto (fun k : ℕ => (word n t s k * E) * (centered n t s * step n t s ^ k)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := places_bound (step_limit ht hu) (distinguished n t s)
  have h : ∃ C : ℝ, ∀ k : ℕ, ‖word n t s k * E‖ ≤ (k:ℝ)*C := by
    refine ⟨B*‖E‖,fun k => ?_⟩
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
  exact (products (decay ht hu) h).2

end
end Theory.KitaevCut.Drift
