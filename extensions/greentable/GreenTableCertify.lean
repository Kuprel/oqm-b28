import GreenTableChecks

/-!
# End-to-end checker for the periodic comparison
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

variable {P : ℕ} {X Y : Sq k} {U : NatSq k}

theorem test_sound (h : test m s r P X Y U = true) :
    GreenRows.Table (matrix X) (matrix Y) m (cast (vec s U)) (scalar (val s P)) := by
  rw [test,Bool.and_eq_true] at h
  have h1 (a : Fin k) := allFin_true h.2 a
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  have he (a b : Fin k) := allFin_true (h1 a).2 b
  simp only [Bool.and_eq_true] at he
  have hw := value_eq h.1 (fun a b => (he a b).1) (fun a b => (he a b).2)
  have hd := den_of_top h.1
  have hm := hd.large
  have hh := h.1
  simp only [topOK,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hb := hh.1.1.1.1.2
  have hp := hh.1.1.1.2
  simp only [entOK,Bool.and_eq_true,beq_iff_eq] at he
  have h0 : vec s U m = 0 := by
    funext a b
    simp [vec,val,(he a b).1.1.1.2]
  have h2 : prev (vec s U) m = 0 := by
    have e : vec s U (m-1) = 0 := by
      funext a b
      simp [vec,val,(he a b).1.1.2]
    cases m with
    | zero => omega
    | succ m => exact e
  refine ⟨hd,?_,?_,?_,?_,?_⟩
  · ext; simp [cast,matrix,h0]
  · rw [← cast_prev]; ext; simp [cast,matrix,h2]
  · intro i hi
    exact recurs_of_equal X Y (vec s U) (val s P)
      (u := ↑(2*2^r:ℕ)) (B := 2^s) (by positivity)
      (fun _ hj a b => val_bound hb (he a b).1.1.1.1 hj)
      (fun _ hj => val_bound hb hp hj) h0 h2 (by positivity)
      (fun a => (h1 a).1) (by simpa using hw) hi
  · intro i _ a b
    simp [cast,vec,val,matrix]
  · intro i hi a b
    have z := each_true (he a b).1.2 i hi
    rw [decide_eq_true_eq] at z
    simp only [cast,matrix,Matrix.of_apply,scalar,val,vec]
    exact_mod_cast z

def checked (m s r P : ℕ) (X Y : Sq k) (U : NatSq k) (L : Bits (n+3) → Fin k)
    (R : Fin k → Bits (n+3)) : Bool :=
  rowsOK L R X Y && test m s r P X Y U

theorem sound {L : Bits (n+3) → Fin k} {R : Fin k → Bits (n+3)}
    (h : checked m s r P X Y U L R = true) : GreenRows.Valid n := by
  rw [checked,Bool.and_eq_true] at h
  exact ⟨Fin k,inferInstance,inferInstance,_,_,_,_,_,_,rows_sound h.1,test_sound h.2⟩

end
end Theory.KitaevPauli.Ring.GreenTable
