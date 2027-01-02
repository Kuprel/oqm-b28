import FirstHitMoment

/-! Stop at the first failure of a singleton path, or at the first simultaneous pair of marks. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def series (n k : ℕ) := ∑ r ∈ Finset.range (k+1), ray (hazard n) (lone n) k r

theorem hazard_ne (n : ℕ) : hazard n ≠ 0 := by
  intro h
  have he := congrArg (plug 0 0) h
  simp [hazard,plug_X,plug_CX] at he

theorem expansion (n k : ℕ) :
    hazard n * series n k + lone n ^ (k+1) = Duo.row n ^ (k+1) := by
  rw [← split_row,add_comm (lone n)]
  exact ray_sum _ _ _

theorem series_zero (n : ℕ) : series n 0 = 1 := by
  simp [series,ray]

theorem series_succ (n k : ℕ) :
    series n (k+1) = Duo.row n * series n k + lone n ^ (k+1) := by
  apply mul_left_cancel₀ (hazard_ne n)
  apply add_right_cancel (b := lone n ^ (k+2))
  rw [expansion]
  calc
    Duo.row n ^ (k+2) =
        Duo.row n * (hazard n * series n k + lone n ^ (k+1)) := by
          rw [expansion,pow_succ']
    _ = _ := by
      rw [← split_row]
      ring

theorem series_bound (n k : ℕ) :
    Contains (lossPoly n (k+1)) (((n+3:ℕ):Two) * ((2^(n+2):ℕ):Two) * series n k) := by
  induction k with
  | zero => exact ⟨0,by rw [series_zero,lossPoly,lossPoly,ends_zero];ring⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ends_lower n (k+1)
    refine ⟨Duo.row n*f + ((2^(n+2):ℕ):Two)*g,?_⟩
    rw [lossPoly,hf,hg,series_succ]
    ring

theorem pair_bound (n k : ℕ) :
    Contains (ceiling n (k+1) + ((n+3:ℕ):Two)*(X*C X)*((2^(n+2):ℕ):Two)*lone n^(k+1))
      (hazard n * color n (k+1)) := by
  obtain ⟨f,hf⟩ := series_bound n k
  refine ⟨hazard n*(X*C X)*f,?_⟩
  have he : ceiling n (k+1) = color n (k+1) + X * (C X *
      (((n+3:ℕ):Two)*((2^(n+2):ℕ):Two)*series n k+f)) := by
    rw [missing,hf]
  have ha : hazard n * ceiling n (k+1) =
      hazard n * color n (k+1) + ((n+3:ℕ):Two)*(X*C X)*((2^(n+2):ℕ):Two)*
      (hazard n * series n k) + hazard n*(X*C X)*f := by rw [he]; ring
  apply add_right_cancel (b := ((n+3:ℕ):Two)*(X*C X)*ceiling n (k+1))
  calc
    _ = hazard n * ceiling n (k+1) +
        ((n+3:ℕ):Two)*(X*C X)*((2^(n+2):ℕ):Two)*lone n^(k+1) := by unfold hazard;ring
    _ = hazard n * color n (k+1) + hazard n*(X*C X)*f +
        ((n+3:ℕ):Two)*(X*C X)*((2^(n+2):ℕ):Two)*
          (hazard n * series n k+lone n^(k+1)) := by rw [ha];ring
    _ = _ := by rw [expansion,ceiling];ring

end
end Theory.KitaevPauli.Ring.FirstHit
