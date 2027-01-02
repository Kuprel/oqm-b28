import BulkReading

/-! Use the same limit for every local expectation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
def sizes : Ultrafilter ℕ := Ultrafilter.of atTop

theorem large (k : ℕ) : ∀ᶠ w : ℕ in (sizes : Filter ℕ), k ≤ w :=
  (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)

theorem small_ratio (c : ℝ) :
    Tendsto (fun w : ℕ => c/((w:ℝ)+1)) (sizes : Filter ℕ) (𝓝 0) := by
  have h : Tendsto (fun w : ℕ => (w:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun w : ℕ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact (tendsto_const_nhds.div_atTop h).mono_left (Ultrafilter.of_le _)

theorem converges (α : ℝ) (X : Register (n+1)) :
    ∃ r, Tendsto (reading α X) (sizes : Filter ℕ) (𝓝 r) := by
  let b := ‖X + Xᴴ‖/2
  have h : (↑(sizes.map (reading α X)) : Filter ℝ) ≤ 𝓟 (Icc (-b) b) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact (large n).mono fun _ hw => abs_le.mp (reading_bound α X hw)
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hr
  exact ⟨r,hr⟩

def value (α : ℝ) (X : Register (n+1)) := (converges α X).choose

theorem towards (α : ℝ) (X : Register (n+1)) :
    Tendsto (reading α X) (sizes : Filter ℕ) (𝓝 (value α X)) :=
  (converges α X).choose_spec

def law (α : ℝ) (n : ℕ) : State (n+1) where
  eval := {
    toFun := value α
    map_add' := by
      intro X Y
      exact tendsto_nhds_unique (towards α (X+Y))
        (((towards α X).add (towards α Y)).congr' ((large n).mono
          fun _ h => (reading_add α X Y h).symm))
    map_smul' := by
      intro c X
      exact tendsto_nhds_unique (towards α (c • X))
        (((towards α X).const_mul c).congr' ((large n).mono
          fun _ h => (reading_smul α c X h).symm))
  }
  unit := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (small_ratio n)
    rw [sub_zero] at h
    exact tendsto_nhds_unique (towards α (1 : Register (n+1)))
      (h.congr' ((large n).mono fun _ hw => (reading_one α n hw).symm))
  positive := by
    intro X h
    exact ge_of_tendsto (towards α X) ((large n).mono fun _ k => reading_positive α h k)
  adjoint := by
    intro X
    exact tendsto_nhds_unique (towards α (Xᴴ)) ((towards α X).congr'
      ((large n).mono fun _ h => (reading_adjoint α X h).symm))

def mean (α : ℝ) {k : ℕ} : Register (k+1) →ₗ[ℝ] ℝ := (law α k).eval

theorem mean_one (α : ℝ) (k : ℕ) : mean α (1 : Register (k+1)) = 1 := (law α k).unit

theorem mean_mono (α : ℝ) {X Y : Register (n+1)} (h : X ≤ Y) :
    mean α X ≤ mean α Y := (law α n).mono h

theorem towards_mean (α : ℝ) (X : Register (n+1)) :
    Tendsto (reading α X) (sizes : Filter ℕ) (𝓝 (mean α X)) := towards α X

end
end Theory.KitaevBlock.Bulk
