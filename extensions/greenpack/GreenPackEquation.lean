import GreenPackCells

/-!
# Proof of the polynomial recurrence without separate column checks
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {L : ℕ → Fin k} {R : Fin k → ℕ} {U : Data k} {P : ℕ → ℤ}

def safe (n k r s : ℕ) : Bool :=
  decide ((↑k * cap n + ↑k * cap n + 2) * (↑(2*2^r:ℕ):ℤ) < (2:ℤ)^s)

theorem equation (hb : 2*2^r < 2^s) (hc : Fits m s r U) (hf : safe n k r s = true)
    (hp : ∀ i ≤ m, |P i| ≤ (↑(2*2^r:ℕ):ℤ)) (hr : ∀ a, R a < 2^(n+3))
    (he : ∀ i ≤ m, ∀ a, cell n s L R U P i a = true) (hi : i ≤ m) :
    matrix (X L R n) * cast (table s U) i + matrix (Y L R n) * shift (cast (table s U)) i +
        shift (shift (cast (table s U))) i = scalar P i • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  apply sub_eq_zero.mp
  ext a b
  have hx := size_lim (n := n) (X L R n) (fun _ _ => z_lim _ _ _) a
  have hy := size_lim (n := n) (Y L R n) (fun _ _ => v_lim _ _ _) a
  rw [safe,decide_eq_true_eq] at hf
  have hbound (j : Fin k) :
      |diff (X L R n) (Y L R n) (table s U) P a j i| < (2:ℤ)^s := by
    refine (diff_bound _ _ _ _ (Int.natCast_nonneg _)
      (fun _ hj f g => unpack_bound hb (hc _ hj f) g) hp _ _ hi).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add hx hy) _)
      (Int.natCast_nonneg _)).trans_lt hf
  have hz := packed_zero hbound (cell_eq hb hc hi a (hr a) (he _ hi a)) b
  rw [← cast_diff,hz,Int.cast_zero,Matrix.zero_apply]

end
end Theory.KitaevPauli.Ring.GreenPack
