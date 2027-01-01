import GreenPackEquation

/-!
# The packed certificate and the comparison theorem
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {L : ℕ → Fin k} {R : Fin k → ℕ} {U : Data k} {P : ℕ}

def header (n k m r s P : ℕ) : Bool :=
  room r s && safe n k r s && topOK m s r P

def rowOK (n m r s P : ℕ) (L : ℕ → Fin k) (R : Fin k → ℕ)
    (U : Data k) (i : ℕ) (a : Fin k) : Bool :=
  small s r k (U i a) &&
  (if m ≤ i+1 then U i a == 0 else true) &&
  (if i < m then compareRow k s (dig s P i) (dig s P (i+1)) (U i a) (U (i+1) a)
    else true) &&
  cell n s L R U (val s P) i a

theorem row_sound (hh : header n k m r s P = true)
    (hr : ∀ a, R a < 2^(n+3))
    (he : ∀ i ≤ m, ∀ a, rowOK n m r s P L R U i a = true) :
    Table (GreenTable.matrix (X L R n)) (GreenTable.matrix (Y L R n)) m (GreenTable.cast (table s U)) (scalar (val s P)) := by
  simp only [header,Bool.and_eq_true] at hh
  simp only [rowOK,Bool.and_eq_true] at he
  have hw := hh.1.1
  have hb := space hw
  have hd := den_of_top hh.2
  have htop := hh.2
  simp only [topOK,Bool.and_eq_true] at htop
  have hp := htop.1.1.1.2
  have hc : Fits m s r U := fun i hi a => (he i hi a).1.1.1
  have hz (i : ℕ) (hi : i ≤ m) (hj : m ≤ i+1) : GreenTable.cast (table s U) i = 0 := by
    ext a b
    have h := (he _ hi a).1.1.2
    rw [ite_eq_left hj,beq_iff_eq] at h
    simp [GreenTable.cast,table,unpackVec,GreenTable.matrix,h,dig]
  refine ⟨hd,hz m le_rfl (by omega),?_,?_,?_,?_⟩
  · have hm := hd.large
    cases m with
    | zero => omega
    | succ m => exact hz m (by omega) le_rfl
  · intro i hi
    exact equation hb hc hh.1.2 (fun _ hj => val_bound hb hp hj)
      hr (fun _ hj b => (he _ hj b).2) hi
  · intro i _ a b
    simp [GreenTable.cast,table,unpackVec,GreenTable.matrix]
  · intro i hi a b
    have h := (he _ hi.le a).1.2
    rw [ite_eq_left hi] at h
    have hs := (small_true hb hp).2
    have hw' := compare_sound hw (hs i (by omega)).le (hs (i+1) (by omega)).le
      (hc _ hi.le a) (hc _ hi a) h b
    simp only [GreenTable.cast,table,GreenTable.matrix,Matrix.of_apply,GreenTable.scalar,GreenTable.val]
    exact_mod_cast hw'

theorem valid_of_rows {d : ℕ}
    (hh : header n k m r s P = true) (ht : routes L R n d = true)
    (he : ∀ i ≤ m, ∀ a, rowOK n m r s P L R U i a = true) :
    GreenRows.Valid n := by
  obtain ⟨h1,h2⟩ := routes_sound L R ht
  exact ⟨Fin k,inferInstance,inferInstance,_,_,_,_,_,_,h1,row_sound hh h2 he⟩

end
end Theory.KitaevPauli.Ring.GreenPack
