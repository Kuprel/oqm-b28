import AccumCommutator
import AccumProduct

/-!
# The charge applied to the sum of all insertions has a finite limit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

def finish (u : Vec n) := (project u * skew n - skew n * project u) * project u

theorem project_right (ht : 0 < t) (hu : Good (D t n) u 0) :
    project u * kernel t n = project u := by
  have h := all_limit ht hu
  apply tendsto_nhds_unique (h.mul_const (kernel t n))
  simpa only [Function.comp_def,pow_succ] using h.comp (tendsto_add_atTop_nat 1)

theorem even_marked (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => D t n * marked t n (2*k)) atTop (𝓝 (finish u)) := by
  have h := all_limit ht hu
  have h1 := ((h.mul_const (skew n)).sub (h.const_mul (skew n))).mul h
  obtain ⟨h2,h3⟩ := vanish ht hu (tick t n)
  simp only [marked_split ht n]
  simpa only [finish,marked,add_zero] using (h1.add h3).add h2

theorem marked_limit (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => D t n * marked t n k) atTop (𝓝 (finish u)) := by
  apply join_halves (even_marked ht hu)
  have h := ((even_marked ht hu).mul_const (kernel t n)).add
    (((even_limit ht hu).const_mul (D t n)).mul_const (tick t n))
  have h1 : finish u * kernel t n = finish u := by
    rw [finish,Matrix.mul_assoc,project_right ht hu]
  rw [h1,project_zero hu,zero_mul,add_zero] at h
  simpa only [marked,places_succ,Matrix.mul_add,Matrix.mul_assoc] using h

theorem at_end (ht : 0 < t) (hu : Good (D t n) u 0) (E : Mat n) :
    Tendsto (fun k : ℕ => (marked t n k * E) * (D t n * kernel t n ^ k)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := places_bound (all_limit ht hu) (tick t n)
  have h : ∃ C : ℝ, ∀ k : ℕ, ‖marked t n k * E‖ ≤ (k:ℝ)*C := by
    refine ⟨B*‖E‖,fun k => ?_⟩
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
  exact (products (damped ht hu) h).2

end
end Theory.KitaevCut.Accum
