import TiltedReturnsFirst

/-! Extract a coefficient at nonnegative weights and separate the constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem term_bound {R : Type} [Semiring R] (f : R[X]) (φ : R →+* ℝ)
    (hφ : ∀ z, 0 ≤ φ z) (ha : 0 ≤ a) (i : ℕ) :
    φ (f.coeff i) * a^i ≤ eval₂ φ a f := by
  rw [eval₂_eq_sum,sum_def]
  have hp : ∀ j ∈ f.support, 0 ≤ φ (f.coeff j)*a^j :=
    fun j _ => mul_nonneg (hφ _) (pow_nonneg ha _)
  by_cases h : i ∈ f.support
  · exact Finset.single_le_sum hp h
  rw [notMem_support_iff.mp h,map_zero,zero_mul]
  exact Finset.sum_nonneg hp

theorem extract (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Two) (i j : ℕ) :
    cell f i j * (a^i*b^j) ≤ plug a b f := by
  have h1 := term_bound f (atOne b) (fun _ => one_eval_nn hb) ha i
  have h2 : cell f i j * b^j ≤ atOne b (f.coeff i) :=
    term_bound (f.coeff i) (Nat.castRingHom ℝ) (fun z => Nat.cast_nonneg z) hb j
  rw [mul_comm (a^i),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg ha _)).trans h1

theorem plug_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Two) : 0 ≤ plug a b f := by
  exact le_trans (by positivity) (extract ha hb f 0 0)

def rest (f : Two) := f.divX * X + C ((f.coeff 0).divX * X)

theorem split (f : Two) : rest f + (cell f 0 0 : Two) = f := by
  have h : (cell f 0 0 : Two) = C (C ((f.coeff 0).coeff 0)) := by
    have hc (m : ℕ) : (C m : ℕ[X]) = (m : ℕ[X]) := by
      simpa only [Nat.cast_id] using (map_natCast (C : ℕ →+* ℕ[X]) m)
    rw [cell,hc,map_natCast]
  rw [rest,add_assoc,h,← C_add,divX_mul_X_add,divX_mul_X_add]

theorem rest_plug (f : Two) (a b : ℝ) :
    plug a b (rest f) = plug a b f - plug 0 0 f := by
  rw [zero_eval,eq_sub_iff_add_eq,← map_natCast (plug a b),← map_add,split]

theorem constant_le (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Two) : plug 0 0 f ≤ plug a b f := by
  have h := plug_pos ha hb (rest f)
  rwa [rest_plug,sub_nonneg] at h

end
end Theory.KitaevPauli.Ring.TiltedReturns
