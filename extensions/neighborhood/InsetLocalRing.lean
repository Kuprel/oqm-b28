import InsetLocalZero
import CutPinRing

/-!
# The periodic energy interpretation, with a uniform estimate for each size
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

open KitaevLimit UnsolvedTargets.Kitaev Set
variable {α c p : ℝ}

def RingZero (x : ℝ) :=
  ∃ E : ℕ → ℝ, (∀ n, ground (n+3) x (E n)) ∧
    Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0)

theorem density_iff (ha : α ∈ Icc (0:ℝ) (1/2)) : densityE α = 0 ↔ RingZero α := by
  constructor
  · intro h
    exact ⟨ringE α,ring_ground α,by simpa only [h] using ring_limit ha⟩
  · rintro ⟨E,hE,he⟩
    exact tendsto_nhds_unique (ground_limit ha hE) he

theorem least_ring (hp : IsLeast {x : ℝ | x ∈ Icc 0 (1/2 : ℝ) ∧ densityE x = 0} p) :
    IsLeast {x : ℝ | x ∈ Icc 0 (1/2 : ℝ) ∧ RingZero x} p := by
  refine ⟨⟨hp.1.1,(density_iff hp.1.1).mp hp.1.2⟩,fun x h => ?_⟩
  exact hp.2 ⟨h.1,(density_iff h.1).mpr h.2⟩

theorem finite_ceiling {n : ℕ} [NeZero n] {E : ℝ} (hn : 3 ≤ n)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hc : 3*α^2/2 < c) (hE : ground n α E) : 0 < E ∧ E < c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := Unpin.restored ha hz hE
  exact ⟨h.1,h.2.trans hc⟩

/-- A common, size independent upper bound works in a smaller neighborhood. -/
theorem energy_interval (hc : 3*α^2/2 < c)
    (h : ∀ᶠ x : ℝ in 𝓝 α, x ∈ Ioo (0:ℝ) (1/2) ∧ densityE x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (α-δ) (α+δ),
      x ∈ Ioo (0:ℝ) (1/2) ∧ RingZero x ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ E, ground n x E → 0 < E ∧ E < c := by
  have cont : Continuous fun y : ℝ => 3*y^2/2 := by fun_prop
  have h1 : ∀ᶠ y : ℝ in 𝓝 α, 3*y^2/2 < c := cont.continuousAt.eventually (gt_mem_nhds hc)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (h.and h1)
  refine ⟨δ/2,by positivity,fun x hx => ?_⟩
  have hx1 : x ∈ Metric.ball α δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨⟨hi,hz⟩,hl⟩ := hh hx1
  exact ⟨hi,(density_iff (Ioo_subset_Icc_self hi)).mp hz,
    fun _ _ hn _ hE => finite_ceiling hn hi hz hl hE⟩

theorem strict_quantitative (hc : 3*α^2/2 < c)
    (h : ∀ᶠ x : ℝ in 𝓝 α, x ∈ Ioo (0:ℝ) (1/2) ∧ densityE x = 0) :
    ∃ p : ℝ, IsLeast {x : ℝ | x ∈ Icc 0 (1/2 : ℝ) ∧ RingZero x} p ∧ p < α ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ E, ground n p E → 0 < E ∧ E < c := by
  obtain ⟨p,hp,_⟩ := least_zero
  have hl := strict_first hp h
  have hp0 : 0 < p := by
    apply lt_of_le_of_ne hp.1.1.1
    intro hz
    have hd := hp.1.2
    rw [← hz,density_origin] at hd
    norm_num at hd
  have hx : p ∈ Ioo (0:ℝ) (1/2) := ⟨hp0,hl.trans h.self_of_nhds.1.2⟩
  have hcost : 3*p^2/2 < c := by
    linarith [pow_le_pow_left₀ hp0.le hl.le 2]
  exact ⟨p,least_ring hp,hl,fun _ _ hn _ hE => finite_ceiling hn hx hp.1.2 hcost hE⟩

end
end Theory.KitaevCut.Inset.Neighborhood
