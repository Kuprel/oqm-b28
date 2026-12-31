import ForwardMove

/-!
# Ordinary loops on a single occupation

At least two thirds of the sites are empty. An empty site has an ordinary idle move.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

theorem empty_site (i j : Fin (n+3)) (h : j ≠ i) : (point i).1 j = 1 := by
  change flip i (vac n) j = 1
  rw [flip_other h]
  rfl

theorem idle_count (i : Fin (n+3)) :
    n+2 ≤ (visits n 1 (point i)).coeff 0 := by
  let p (j : Fin (n+3)) :=
    advance ((point i).1 j) (C (targets n (point i))) (C (targets n (turn j (point i))))
  have hp : visits n 1 (point i) = ∑ j, p j := by simp only [p,visits]
  have hn : ∑ j : Fin (n+3), (if j=i then 0 else 1 : ℕ) = n+2 := by
    have hs (j : Fin (n+3)) : (if j=i then 0 else 1 : ℕ) + (if j=i then 1 else 0) = 1 := by
      split <;> rfl
    have h := Finset.sum_congr (s₂ := Finset.univ) rfl (fun j _ => hs j)
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin, mul_one] at h
    omega
  rw [hp,finsetSum_coeff,← hn]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : j = i
  · simp [he]
  simp [p,advance,empty_site i j he,he,targets_point]

theorem return_lower (n : ℕ) : 2 ≤ 3*D n 1 0 := by
  have h : (n+3)*(n+2) ≤ ret n 1 0 := by
    rw [ret,returns,finsetSum_coeff]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i => fun _ => idle_count (n := n) i
  have hh : 2*(n+3)^2 ≤ 3*ret n 1 0 := by nlinarith
  rw [D_ratio,← mul_div_assoc,le_div_iff₀ (pow_pos (sites_pos n) _)]
  unfold sites
  exact_mod_cast hh


end
end Theory.KitaevPauli.Ring.Forward
