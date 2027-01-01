import GreenTableLoops

/-!
# Checking every flip row in the odd sector
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {L : Bits (n+3) → Fin k} {R : Fin k → Bits (n+3)}
variable {X Y : Fin k → Fin k → ℤ}

def matrix (X : Fin k → Fin k → ℤ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (X i j : ℝ)

def labels (L : Bits (n+3) → Fin k) : Config n → Fin k := fun x => L x.1

def single (L : Bits (n+3) → Fin k) (x : Bits (n+3)) (i : Fin k) : ℤ :=
  if L x = i then 1 else 0

def zEntry (L : Bits (n+3) → Fin k) (x : Bits (n+3)) (i : Fin k) : ℤ :=
  sumFin fun j : Fin (n+3) => if x j = 0 then
    ↑(n+3 : ℕ) * (single L x i - single L (pairFlip (j+1) x) i) else 0

def vEntry (L : Bits (n+3) → Fin k) (x : Bits (n+3)) (i : Fin k) : ℤ :=
  sumFin fun j : Fin (n+3) => (if x j = 0 then 2 * single L x i else 0) -
    single L (pairFlip (j+1) x) i

def rowsOK (L : Bits (n+3) → Fin k) (R : Fin k → Bits (n+3)) (X Y : Fin k → Fin k → ℤ) : Bool :=
  (allFin fun i => (sign (n+3) (R i) == -1) && (L (R i) == i)) &&
  allBits (n+3) (fun x => if sign (n+3) x = -1 then
    allFin (fun i => (X (L x) i == zEntry L x i) && (Y (L x) i == vEntry L x i)) else true)

theorem single_cast (L : Bits (n+3) → Fin k) (x : Config n) (i : Fin k) :
    (single L x.1 i : ℝ) = mark (labels L) x i := by
  by_cases h : L x.1 = i <;> simp [single,mark,labels,h]

theorem rows_sound (h : rowsOK L R X Y = true) :
    GreenRows.Rows (labels L) (matrix X) (matrix Y) := by
  rw [rowsOK,Bool.and_eq_true] at h
  have e (x : Config n) (i : Fin k) :
      X (L x.1) i = zEntry L x.1 i ∧ Y (L x.1) i = vEntry L x.1 i := by
    have f := allBits_true h.2 x.1
    rw [ite_eq_left ((sign_iff _).mpr x.2)] at f
    simpa only [Bool.and_eq_true,beq_iff_eq] using allFin_true f i
  constructor
  · intro i
    have g := allFin_true h.1 i
    simp only [Bool.and_eq_true,beq_iff_eq,sign_iff] at g
    exact ⟨⟨R i,g.1⟩,g.2⟩
  · intro x i
    change (X (L x.1) i:ℝ) = _
    rw [(e x i).1,zEntry,sumFin_eq,Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have u : (single L (pairFlip (j+1) x.1) i:ℝ) = mark (labels L) (turn j x) i :=
      single_cast _ (turn j x) _
    by_cases hj : x.1 j = 0
    · rw [ite_eq_left hj,Int.cast_mul,Int.cast_sub,single_cast,u]
      simp [occ,hj,count]
    · simp [occ,hj]
  · intro x i
    change (Y (L x.1) i:ℝ) = _
    rw [(e x i).2,vEntry,sumFin_eq,Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have u : (single L (pairFlip (j+1) x.1) i:ℝ) = mark (labels L) (turn j x) i :=
      single_cast _ (turn j x) _
    rw [Int.cast_sub,u]
    by_cases hj : x.1 j = 0
    · rw [ite_eq_left hj,Int.cast_mul,single_cast]
      simp [occ,hj]
    · simp [occ,hj]

end
end Theory.KitaevPauli.Ring.GreenTable
