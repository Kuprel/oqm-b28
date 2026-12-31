import CentralEnergy

/-!
# An exact zero-density test at one coefficient per ring size
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

/-- The mode of the binomial reference weights. -/
def index (n : ℕ) (α : ℝ) := focus n (1-2*α)

def Test (n : ℕ) (α : ℝ) := High n (index n α)

theorem transform_mem (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    1-2*α ∈ Icc (0:ℝ) (1/12) := ⟨by linarith [ha.2],by linarith [ha.1]⟩

theorem index_anti (n : ℕ) : Antitone (index n) :=
  fun _ _ h => index_mono n (by linarith)

theorem pass (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (n : ℕ) : Test n α :=
  high_of_zero (transform_mem ha) (by rw [show (1-(1-2*α))/2 = α by ring]; exact hz) n

theorem Test.bound (h : Test n α) (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    ((n+3:ℕ):ℝ)*densityE α < 13 := by
  have h1 := high_density (transform_mem ha) h
  rwa [show (1-(1-2*α))/2 = α by ring] at h1

theorem zero_iff_unbounded (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ m : ℕ, ∃ n ≥ m, Test n α := by
  refine ⟨fun h m => ⟨m,le_rfl,pass ha h m⟩,fun h => ?_⟩
  apply le_antisymm _ (density_nonneg ⟨by linarith [ha.1],ha.2⟩)
  by_contra! hp
  obtain ⟨m,hm⟩ := exists_nat_gt (13/densityE α)
  obtain ⟨n,hn,ht⟩ := h m
  have he : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  exact (ht.bound ha).not_ge ((div_lt_iff₀ hp).mp (hm.trans_le he)).le

theorem zero_iff_every (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ n : ℕ, Test n α :=
  ⟨pass ha,fun h => (zero_iff_unbounded ha).mpr fun m => ⟨m,le_rfl,h m⟩⟩

theorem positive_iff (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    0 < densityE α ↔ ∃ n, amount n * count n (steps n) (index n α) < reference n (index n α) := by
  have h0 : 0 ≤ densityE α := density_nonneg ⟨by linarith [ha.1],ha.2⟩
  rw [lt_iff_le_and_ne,and_iff_right h0,ne_comm,Ne,zero_iff_every ha,not_forall]
  exact exists_congr fun n => not_le

theorem passing_interval (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hb : β ∈ Icc α (1/2))
    (hz : densityE α = 0) (h : ∀ m : ℕ, ∃ n ≥ m,
      Test n α → ∀ j, j ≤ index n α → High n j) : densityE β = 0 := by
  apply (zero_iff_unbounded ⟨ha.1.trans hb.1,hb.2⟩).mpr
  intro m
  obtain ⟨n,hn,ht⟩ := h m
  exact ⟨n,hn,ht (pass ha hz n) _ (index_anti n hb.1)⟩

end
end Theory.KitaevPauli.Ring.Central
