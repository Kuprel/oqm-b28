import GreenPackWords

/-!
# Equality of vectors from bounded integer coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def packed (s : ℕ) (x : Fin k → ℤ) : ℤ := ∑ j : Fin k, (2:ℤ)^(s*j.val) * x j

def units (s : ℕ) (i : Fin k) : ℤ := (2:ℤ)^(s*i.val)

theorem packed_add (x y : Fin k → ℤ) : packed s (fun i => x i + y i) =
    packed s x + packed s y := by simp [packed,mul_add,Finset.sum_add_distrib]

theorem packed_sub (x y : Fin k → ℤ) : packed s (fun i => x i - y i) =
    packed s x - packed s y := by simp [packed,mul_sub,Finset.sum_sub_distrib]

theorem packed_mul (x : Fin k → ℤ) (u : ℤ) : packed s (fun i => u * x i) =
    u * packed s x := by
  simp only [packed,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem packed_zero {x : Fin k → ℤ} (hx : ∀ j, |x j| < (2:ℤ)^s)
    (h : packed s x = 0) (j : Fin k) : x j = 0 := by
  let f (i : ℕ) : ℤ := if hi : i < k then x ⟨i,hi⟩ else 0
  have h1 (i : ℕ) (hi : i < k) : |f i| < (2:ℤ)^s := by simpa [f,hi] using hx ⟨i,hi⟩
  have h2 : ∑ i ∈ Finset.range k, ((2:ℤ)^s)^i * f i = 0 := by
    rw [packed,Finset.sum_fin_eq_sum_range] at h
    simpa [f,pow_mul,mul_dite] using h
  simpa [f] using residual_zero (by positivity) k f h1 h2 j j.isLt

theorem packed_eq {x y : Fin k → ℤ} (hx : ∀ j, |x j - y j| < (2:ℤ)^s)
    (h : packed s x = packed s y) : x = y := by
  funext j
  exact sub_eq_zero.mp (packed_zero hx ((packed_sub x y).trans (sub_eq_zero.mpr h)) j)

def unpackVec (k s w : ℕ) (j : Fin k) : ℤ := ↑(dig s w j.val)

theorem packed_unpack {w : ℕ} (hb : 2*2^r < 2^s) (hc : small s r k w = true) :
    packed s (unpackVec k s w) = ↑w := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℤ) (unpack w k (small_true hb hc).1)
  rw [pk] at h
  push_cast at h
  rw [packed,Finset.sum_fin_eq_sum_range,← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dite_eq_left (Finset.mem_range.mp hi),unpackVec,mul_comm]

end
end Theory.KitaevPauli.Ring.GreenPack
