import ResetMove

/-!
# Overlap after projecting at the same site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

theorem part_idem (j : Fin (n+3)) (u : Vec n) : part j (part j u) = part j u := by
  funext x
  simp only [part,turn_same,turn_twice]
  split <;> ring

theorem part_inner (j : Fin (n+3)) (u v : Vec n) :
    u ⬝ᵥ part j v = part j u ⬝ᵥ part j v := by
  let f (x : Config n) := (u x - part j u x) * part j v x
  let e : Equiv.Perm (Config n) := ⟨turn j,turn j,turn_twice j,turn_twice j⟩
  have hx (x : Config n) : f x + f (turn j x) = 0 := by
    simp only [f,part,turn_same,turn_twice]
    split <;> ring
  have h : (∑ x, f x) + (∑ x, f (turn j x)) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [hx,Finset.sum_const_zero]
  have ht : (∑ x, f (turn j x)) = ∑ x, f x := Equiv.sum_comp e f
  rw [ht] at h
  simp only [f,sub_mul,Finset.sum_sub_distrib] at h
  unfold dotProduct
  linarith only [h]

theorem ordinary_invariant (u : Vec n) :
    flat n ⬝ᵥ (kernel 0 n *ᵥ u) = size n * (flat n ⬝ᵥ u) := by
  rw [dot_symm (kernel_symm _ _),flat_walk,dotProduct_smul,smul_eq_mul,dotProduct_comm]

theorem extra_inner (u v : Vec n) :
    u ⬝ᵥ (extra n *ᵥ v) = 2 * ∑ j : Fin (n+3), part j u ⬝ᵥ part j v := by
  simp_rw [← part_inner]
  unfold dotProduct
  simp only [extra_row,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem extra_nonneg (u : Vec n) : 0 ≤ u ⬝ᵥ (extra n *ᵥ u) := by
  rw [extra_inner]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

def pair (u v : Vec n) := (u ⬝ᵥ (extra n *ᵥ v)) / (size n * (u ⬝ᵥ v))

def mean (u : Vec n) := pair (flat n) u

theorem pair_projections (u v : Vec n) :
    pair u v = (2 * ∑ j : Fin (n+3), part j u ⬝ᵥ part j v) / (size n * (u ⬝ᵥ v)) := by
  rw [pair,extra_inner]

theorem pair_comm (u v : Vec n) : pair u v = pair v u := by
  rw [pair,pair,dot_symm (extra_symm _),dotProduct_comm u v]

theorem mean_empty (u : Vec n) :
    mean u = (2 * ∑ x, (∑ j : Fin (n+3), if x.1 j = 0 then (0:ℝ) else u x)) /
      (size n * (flat n ⬝ᵥ u)) := by
  rw [mean,pair,dot_symm (extra_symm _)]
  congr 1
  unfold dotProduct
  simp only [extra_row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  unfold part flat
  split <;> ring

end
end Theory.KitaevPauli.Ring.Reset
