import SusceptibilitySimple

/-!
# Right continuity of the finite ground state at zero
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

section
variable {ι β : Type} [Fintype ι] {l : Filter β}

theorem mulVec_limit {A : β → Matrix ι ι ℝ} {V : β → ι → ℝ}
    {M : Matrix ι ι ℝ} {v : ι → ℝ}
    (ha : Tendsto A l (𝓝 M)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun k => A k *ᵥ V k) l (𝓝 (M *ᵥ v)) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M,v)).comp (ha.prodMk_nhds hv)

theorem dot_limit {U V : β → ι → ℝ} {f v : ι → ℝ}
    (hu : Tendsto U l (𝓝 f)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun k => U k ⬝ᵥ V k) l (𝓝 (f ⬝ᵥ v)) :=
  ((continuous_fst.dotProduct continuous_snd).tendsto (f,v)).comp (hu.prodMk_nhds hv)
end

theorem right_side : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r :=
  self_mem_nhdsWithin

theorem right_zero : Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem inserted_range (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    inserted t r (n+1) ∈ Icc (value t n ^ 2) (value t n ^ 2 + r^2) := by
  rw [value_sq ht,← inserted_zero ht]
  have a := deficit_bounds (r := 0) ht le_rfl (n+1)
  have b := trial ht le_rfl hr (n+1)
  rw [le_antisymm a.2 a.1,sub_zero,mul_zero,add_zero] at b
  exact ⟨inserted_mono ht le_rfl hr _,b⟩

theorem inserted_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => inserted t r (n+1)) (𝓝[>] (0:ℝ)) (𝓝 (value t n ^ 2)) := by
  have a := (tendsto_const_nhds (x := value t n ^ 2)).add (right_zero.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (right_side.mono fun _ hr => (inserted_range ht hr.le n).1)
    (right_side.mono fun _ hr => (inserted_range ht hr.le n).2)

theorem signed_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => signed t r (n+1)) (𝓝[>] (0:ℝ)) (𝓝 (value t n)) := by
  have a := (inserted_limit ht n).sqrt
  rw [Real.sqrt_sq (value_pos ht n).le] at a
  refine a.congr' ?_
  filter_upwards [right_side] with r hr
  exact Real.sqrt_sq (signed_pos ht hr.le _).le

theorem charge_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => insertSite t r n) (𝓝[>] (0:ℝ)) (𝓝 (insertSite t 0 n)) := by
  have a := (tendsto_const_nhds (x := insertSite t 0 n)).add
    (right_zero.smul (tendsto_const_nhds (x := T (n+1))))
  rw [zero_smul,add_zero] at a
  exact a.congr' (Eventually.of_forall fun r => by
    simpa only [sub_zero] using (vary ht 0 r n).symm)

theorem state_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => state t r (n+1)) (𝓝[>] (0:ℝ))
      (𝓝 (Sum.elim (u t n) 0 : Cube (n+2) → ℝ)) := by
  apply sphere_compact.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [right_side] with r hr
    exact (state_good ht hr.le (n+1)).unit
  intro v hv hc
  obtain ⟨R,hv',hr⟩ := hc.exists_seq_tendsto
  have hp := hr.eventually right_side
  refine zero_unique ht ?_ hv ?_
  · exact ge_of_tendsto hv' (hp.mono fun _ h => (state_good ht h.le _).nonneg)
  have hq := (charge_limit ht (n+1)).comp hr
  refine tendsto_nhds_unique_of_eventuallyEq (mulVec_limit (hq.mul hq) hv')
    (((inserted_limit ht n).comp hr).smul hv') ?_
  filter_upwards [hp] with i hi
  exact (state_good ht hi.le (n+1)).sq


end
end Theory.KitaevCut.Susceptibility
