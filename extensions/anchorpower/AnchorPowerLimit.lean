import AnchorPowerOrbit

/-! The normalized powers converge without any quantitative gap assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorPower
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorAngle

def cost (t : ℝ) (n : ℕ) (v : V n) := 2 * (shift t n)⁻¹ ^ 2 * q (D t n) v

theorem vanishing (ht : 0 < t) (n : ℕ) :
    Tendsto (fun i => cost t n (orbit t n i)) atTop (𝓝 0) := by
  have hl := tendsto_atTop_ciInf (decreasing ht n)
    (show BddBelow (Set.range (size t n)) from ⟨0,by rintro _ ⟨i,rfl⟩; exact dot_self_nonneg _⟩)
  have hd := hl.sub (hl.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => mul_nonneg (by positivity) (dot_self_nonneg _)) fun i => ?_
  change cost t n _ ≤ size t n i - size t n (i+1)
  rw [le_sub_iff_add_le',size,next]
  exact descent ht _

theorem bounded (ht : 0 < t) (n i : ℕ) (x : Cube n) : orbit t n i x ∈ Icc (-1:ℝ) 1 := by
  have h : orbit t n i x * orbit t n i x ≤ 1 := (Finset.single_le_sum
    (f := fun y => orbit t n i y * orbit t n i y) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ x)).trans (at_most_one ht _ _)
  exact ⟨by nlinarith only [h],by nlinarith only [h]⟩

theorem limit (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (orbit t n) atTop (𝓝 (u (vac n) • u)) := by
  apply (isCompact_Icc (a := fun _ : Cube n => (-1:ℝ)) (b := fun _ => 1)
    ).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun i =>
      ⟨fun j => (bounded ht n i j).1,fun j => (bounded ht n i j).2⟩
  intro v _ hc
  obtain ⟨F,hv,hf⟩ := hc.exists_seq_tendsto
  have ec : Continuous (cost t n) := continuous_const.mul (continuous_q _)
  have he : cost t n v = 0 :=
    tendsto_nhds_unique (ec.continuousAt.tendsto.comp hv) ((vanishing ht n).comp hf)
  have pos : 0 < 2 * (shift t n)⁻¹ ^ 2 := by have := shift_pos t n; positivity
  have kernel : D t n *ᵥ v = 0 := dot_self_eq_zero' ((mul_eq_zero.mp he).resolve_left pos.ne')
  have cc : Continuous fun x => u ⬝ᵥ x := by unfold dotProduct; fun_prop
  have fixed' : u ⬝ᵥ v = u (vac n) := tendsto_nhds_unique_of_eventuallyEq
    (cc.continuousAt.tendsto.comp hv) tendsto_const_nhds
    (Eventually.of_forall fun i => overlap ht hu (F i))
  obtain ⟨c,rfl⟩ := multiple ht hu v kernel
  rw [dotProduct_smul,hu.unit,smul_eq_mul,mul_one] at fixed'
  rw [fixed']

end
end Theory.KitaevCut.AnchorPower
