import GreenPackAction

/-!
# Uniform bounds for both sets of row coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def cap (n : ℕ) : ℤ := (↑n+3)*(↑n+3)

theorem within {u : Fin (n+3) → ℤ} (hu : ∀ j, |u j| ≤ (↑n+3:ℤ)) :
    |sumFin u| ≤ cap n := by
  rw [sumFin_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j (_ : j ∈ Finset.univ) => hu j)).trans ?_)
  simp [cap]

theorem z_lim (L : Bits (n+3) → Fin k) (x : Bits (n+3)) (i : Fin k) :
    |zEntry L x i| ≤ cap n := by
  apply within
  intro j
  simp only [GreenTable.single]
  rw [abs_le]
  split_ifs <;> omega

theorem v_lim (L : Bits (n+3) → Fin k) (x : Bits (n+3)) (i : Fin k) :
    |vEntry L x i| ≤ cap n := by
  apply within
  intro j
  simp only [GreenTable.single]
  rw [abs_le]
  split_ifs <;> omega

theorem lim_eq (hb : 2 * cap n < (2:ℤ)^s)
    {x y : Fin k → ℤ} (hx : ∀ i, |x i| ≤ cap n) (hy : ∀ i, |y i| ≤ cap n)
    (he : packed s x = packed s y) : x = y := by
  refine packed_eq (fun i => ?_) he
  exact (abs_sub _ _).trans_lt ((add_le_add (hx i) (hy i)).trans_lt
    (by rw [← two_mul]; exact hb))

theorem size_lim (X : Sq k) (h : ∀ a b, |X a b| ≤ cap n) (a : Fin k) :
    size X a ≤ (k:ℤ) * cap n := by
  rw [size,sumFin_eq]
  exact (Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h a b)).trans (by simp)

end
end Theory.KitaevPauli.Ring.GreenPack
