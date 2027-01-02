import FirstHitPoint

/-! A polynomial for the walks that stay singletons throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def lone (n : ℕ) : Two := ((n+2:ℕ):Two) + ((n+3:ℕ):Two)*(C X+X)
def hazard (n : ℕ) : Two := 1+((n+3:ℕ):Two)*(X*C X)

theorem split_row (n : ℕ) : lone n + hazard n = Duo.row n := by
  unfold lone hazard Duo.row
  push_cast
  ring

theorem paint_sum (i : Fin (n+3)) (p : Two) :
    (∑ v : Fin (n+3), ((if v = i then 0 else (1+C X+X)*p) +
       ((if v+1 = i then C X*p else 0) + (if v+1+1 = i then X*p else 0)))) = lone n * p := by
  have he (a : Two) : (∑ v : Fin (n+3), if v = i then 0 else a) = ((n+2:ℕ):Two)*a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [ite_eq_left rfl,zero_add]
    have hk : (Finset.univ.erase i).card = n+2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    rw [← hk,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.mem_erase.mp hv).1
  have hm (a : Two) (g : Fin (n+3) ≃ Fin (n+3)) :
      (∑ v, if g v = i then a else 0) = a := by
    rw [Equiv.sum_comp g (fun v => if v = i then a else 0)]
    simp
  have h₁ : (∑ v, if v+1 = i then C X*p else 0) = C X*p := hm _ (Equiv.addRight 1)
  have h₂ : (∑ v, if v+1+1 = i then X*p else 0) = X*p :=
    hm _ ((Equiv.addRight 1).trans (Equiv.addRight 1))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,h₁,h₂,lone]
  push_cast
  ring

theorem single_paths (n k : ℕ) (i : Fin (n+3)) :
    Contains (build (C X) X (targets n) k (point i)) (lone n ^ k) := by
  induction k generalizing i with
  | zero => exact ⟨0,by simp [build,targets_point]⟩
  | succ k ih =>
    rw [build,pow_succ',← paint_sum i]
    exact sum_contains _ _ (paint_lower _ _ ih i)

theorem ends_lower (n k : ℕ) :
    Contains (ends n k) (((n+3:ℕ):Two)*lone n ^ k) := by
  have hh := sum_contains _ _ (single_paths n k)
  simpa only [ends,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

end
end Theory.KitaevPauli.Ring.FirstHit
