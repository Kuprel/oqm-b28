import ArrowReturn

/-!
# Power convergence of the normalized walk, including odd lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n} {P J : Mat n}

def kernel (t : ℝ) (n : ℕ) := (scale n t)⁻¹ • walk n t
def project (u : Vec n) := vecMulVec u u

theorem project_act (u x : Vec n) : project u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  rw [project,vecMulVec_mulVec]
  simp [mul_comm]

theorem project_zero (hu : Good (D t n) u 0) : D t n * project u = 0 := by
  rw [project,mul_vecMulVec,hu.eig,zero_smul]
  ext
  simp

theorem project_fixed (ht : 0 < t) (hu : Good (D t n) u 0) : kernel t n * project u = project u := by
  rw [project,mul_vecMulVec,kernel,smul_mulVec,mode ht hu,inv_smul_smul₀ (scale_pos ht n).ne']

theorem even_limit (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => kernel t n ^ (2*k)) atTop (𝓝 (project u)) := by
  have hc := radius_nonneg ht hu
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h := tendsto_even (hu.pos (site ht n).neg (site ht n).conn)
    (stay_nonneg (layer_nonneg ht.le) hc) (stay_symm (layer_symm ht n) _)
    ((stay_iff hc).mpr (layer_mode ht hu)) (Pi.single j 1)
  rw [end_projection ht hu,← project_act] at h
  simp only [mulVec_single_one] at h
  exact tendsto_pi_nhds.mp h i

theorem join_halves {X : Type} [TopologicalSpace X] {f : ℕ → X} {z : X}
    (he : Tendsto (fun k => f (2*k)) atTop (𝓝 z))
    (ho : Tendsto (fun k => f (2*k+1)) atTop (𝓝 z)) :
    Tendsto f atTop (𝓝 z) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((he.eventually hs).and (ho.eventually hs))
  refine eventually_atTop.2 ⟨2*N,fun k hk => ?_⟩
  have h := hN (k/2) (by omega)
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with h'|h'
  · exact h'.symm ▸ h.1
  · exact h'.symm ▸ h.2

theorem all_limit (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => kernel t n ^ k) atTop (𝓝 (project u)) := by
  apply join_halves (even_limit ht hu)
  have h := (even_limit ht hu).const_mul (kernel t n)
  simpa only [pow_succ',project_fixed ht hu] using h

end
end Theory.KitaevCut.Accum
