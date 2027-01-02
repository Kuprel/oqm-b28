import ReboundLate

/-! Paths confined to singletons give a geometric lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Rebound
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open LightWalk Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q α β : ℝ}

open Polynomial

theorem eval_nonneg {R : Type} [CommSemiring R] (f : R →+* ℝ)
    (hf : ∀ a, 0 ≤ f a) (hs : 0 ≤ s) (p : R[X]) : 0 ≤ eval₂ f s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_nonneg hp hq
  | monomial i x => rw [eval₂_monomial]; exact mul_nonneg (hf _) (pow_nonneg hs _)

theorem plug_nonneg (ht : 0 ≤ t) (hs : 0 ≤ s) (p : Two) : 0 ≤ plug t s p :=
  eval_nonneg (atOne s) (fun q => eval_nonneg (Nat.castRingHom ℝ)
    (fun a => Nat.cast_nonneg a) hs q) ht p

theorem back_floor (hs : 0 ≤ s) (n k : ℕ) :
    ((n+3:ℕ):ℝ) * (((n+2:ℕ):ℝ) + ((n+3:ℕ):ℝ)*(s+s))^k ≤ back s n k := by
  have he : plug s s (ends n k) = back s n k := by
    simp only [ends_plug,Duo.pinned,same_iters,back,fromOne]
  obtain ⟨p,hp⟩ := ends_lower n k
  rw [← he,hp,map_add,map_mul,map_pow,lone,map_add,map_mul,map_add,plug_X,plug_CX]
  simp only [map_natCast]
  exact le_add_of_nonneg_right (plug_nonneg hs hs p)

theorem drop_pos (hs : 0 < s) (n k : ℕ) : 0 < dropAt s n k := by
  rw [drop_formula hs.le]
  exact div_pos (mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (back_floor hs.le n k)))
    (pow_pos (factor_pos hs.le n) _)

end
end Theory.KitaevPauli.Ring.Rebound
