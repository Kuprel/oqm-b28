import GreenTableError

/-!
# Testing signs, sizes and the packed equation
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

open Theory.KitaevCut.PackedCut

def topOK (m s r P : ℕ) : Bool :=
  decide (2 ≤ m) && decide (2*2^r < 2^s) && small s r (m+1) P &&
  (dig s P 0 == 0) && (dig s P 1 == 0) &&
  each (fun i => decide (0 < dig s P (i+2))) (m-1)

def entOK (m s r P x : ℕ) : Bool :=
  small s r (m+1) x && (dig s x m == 0) && (dig s x (m-1) == 0) &&
  each (fun i => decide (dig s x (i+1) * dig s P i ≤ dig s x i * dig s P (i+1))) m

def wide (U : NatSq k) : Sq k := fun a b => ↑(U a b)

def valueOK (s P : ℕ) (X Y : Sq k) (U : NatSq k) (a b : Fin k) : Bool :=
  (mult X (wide U) a b + (2:ℤ)^s * mult Y (wide U) a b + ((2:ℤ)^s)^2 * wide U a b) ==
  (if a = b then (P:ℤ) else 0)

def test (m s r P : ℕ) (X Y : Sq k) (U : NatSq k) : Bool :=
  topOK m s r P &&
  allFin (fun a =>
    decide ((size X a + size Y a + 2) * (↑(2*2^r:ℕ):ℤ) < (2:ℤ)^s) &&
    allFin (fun b => entOK m s r P (U a b) && valueOK s P X Y U a b))

variable {P x : ℕ} {X Y : Sq k} {U : NatSq k}

theorem den_of_top (h : topOK m s r P = true) : Green.Den m (scalar (val s P)) := by
  simp only [topOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hm,_⟩,_⟩,h0⟩,h1⟩,hp⟩
  refine ⟨hm,by simp [scalar,val,h0],by simp [scalar,val,h1],?_⟩
  intro i hi hj
  have e := each_true hp (i-2) (by omega)
  rw [decide_eq_true_eq,Nat.sub_add_cancel hi] at e
  simp only [scalar,val]
  exact_mod_cast e

theorem value_eq (ht : topOK m s r P = true) (hu : ∀ a b, entOK m s r P (U a b) = true)
    (he : ∀ a b, valueOK s P X Y U a b = true) :
    pencil (matrix X) (matrix Y) ((2:ℤ)^s) * series m (cast (vec s U)) ((2:ℤ)^s) =
      Green.poly m (scalar (val s P)) ((2:ℤ)^s) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  simp only [topOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hb := ht.1.1.1.1.2
  have hp := ht.1.1.1.2
  have hs (a b) : small s r (m+1) (U a b) = true := by
    have ha := hu a b
    simp only [entOK,Bool.and_eq_true] at ha
    exact ha.1.1.1
  have f : Green.poly m (scalar (val s P)) ((2:ℝ)^s) = ↑P := by
    rw [← val_sum hb hp]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  push_cast
  rw [vec_sum hb hs,f,pencil,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul]
  ext a b
  have w := congrArg (fun x : ℤ => (x:ℝ)) (eq_of_beq (he a b))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ite,Int.cast_zero,
    Int.cast_natCast,cast_mult] at w
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Matrix.one_apply]
  rw [mul_ite,mul_zero,mul_one]
  exact w

end
end Theory.KitaevPauli.Ring.GreenTable
