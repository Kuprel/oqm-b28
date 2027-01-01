import GreenPackProducts

/-!
# From the packed integers to the matrix action on columns
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

abbrev Data (k : ℕ) := ℕ → Fin k → ℕ

def table (s : ℕ) (U : Data k) : ℕ → Sq k :=
  fun i a => unpackVec k s (U i a)

def lag (U : Data k) : Data k
  | 0 => fun _ => 0
  | i+1 => U i

theorem lag_eq (U : Data k) : table s (lag U) = prev (table s U) := by
  funext i a b
  cases i with
  | zero => simp [table,unpackVec,GreenTable.prev,lag,dig]
  | succ i => rfl

def Fits (m s r : ℕ) (U : Data k) : Prop :=
  ∀ i ≤ m, ∀ a, small s r k (U i a) = true

theorem Fits.lagged {U : Data k} (h : Fits m s r U) :
    Fits m s r (lag U) := by
  intro i hi a
  cases i with
  | zero => simp [lag,small]
  | succ i => exact h i (by omega) a

theorem packed_mult {U : Data k} (hb : 2*2^r < 2^s) (hc : Fits m s r U)
    (hi : i ≤ m) (A : Sq k) (a : Fin k) :
    packed s (mult A (table s U i) a) = ∑ b, A a b * (U i b:ℤ) := by
  simp only [packed,mult,sumFin_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← packed_unpack hb (hc _ hi b),packed,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [table]; ring

theorem packed_same (p : ℤ) (a : Fin k) :
    packed s (fun j => if a = j then p else 0) = p * units s a := by
  rw [packed,Finset.sum_eq_single a]
  · rw [ite_eq_left rfl,units,mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

variable {L : ℕ → Fin k} {R : Fin k → ℕ} {U : Data k} {P : ℕ → ℤ}

def cell (n s : ℕ) (L : ℕ → Fin k) (R : Fin k → ℕ) (U : Data k) (P : ℕ → ℤ)
    (i : ℕ) (a : Fin k) : Bool :=
  (zRun L n (R a) (fun b => ↑(U i b)) +
   vRun L n (R a) (fun b => ↑(lag U i b)) + ↑(lag (lag U) i a)) == (P i * units s a)

theorem cell_eq (hb : 2*2^r < 2^s) (hc : Fits m s r U)
    (hi : i ≤ m) (a : Fin k) (hr : R a < 2^(n+3)) (he : cell n s L R U P i a = true) :
    packed s (fun b => diff (X L R n) (Y L R n) (table s U) P a b i) = 0 := by
  have h := eq_of_beq he
  rw [z_run L hr,v_run L hr] at h
  unfold diff
  rw [packed_sub,packed_add,packed_add,packed_same,← lag_eq,← lag_eq,
    packed_mult hb hc hi,packed_mult hb hc.lagged hi]
  have hz : packed s (table s (lag (lag U)) i a) = ↑(lag (lag U) i a) :=
    packed_unpack hb (hc.lagged.lagged _ hi _)
  rw [hz]
  exact sub_eq_zero.mpr h

end
end Theory.KitaevPauli.Ring.GreenPack
