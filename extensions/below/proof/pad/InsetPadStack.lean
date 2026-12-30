import InsetPadRoute

/-!
# Stacking rows at a common precision
-/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Board Ends.Line.Rim
namespace Board

def sliceRow (i : ℕ) (A B C D E F : Board) :=
  if i = 0 then A else if i = 1 then B else if i = 2 then C else if i = 3 then D else
    if i = 4 then E else F

def stack (l : Bool) (n : ℕ) (A B C D E F G : Board) : Board where
  cell i := if i < layers l*n then (sliceRow (i/n) A B C D E F).cell (i%n)
    else G.cell (i-layers l*n)
  row i := if i < layers l*n then (sliceRow (i/n) A B C D E F).row (i%n)
    else G.row (i-layers l*n)
  cap := A.cap+B.cap+C.cap+D.cap+E.cap+F.cap+G.cap

structure GoodRow (A : Board) (i k : ℕ) : Prop where
  packed : A.row i = pack k (A.cell i)
  limit : ∀ j < k, |A.cell i j| ≤ (A.cap:ℤ)

theorem GoodRow.copy {A B : Board} {i k j : ℕ} (h : GoodRow A i k)
    (hc : B.cell j = A.cell i) (hr : B.row j = A.row i) (hb : A.cap ≤ B.cap) :
    GoodRow B j k :=
  ⟨by rw [hr,hc,h.packed],by
    intro t ht
    rw [hc]
    exact (h.limit t ht).trans (by exact_mod_cast hb)⟩

theorem Fits.good {A : Board} {m n i : ℕ} (h : Fits m n A) (hi : i < m) :
    GoodRow A i n := ⟨h.packed _ hi,h.limit _ hi⟩

variable {A B C D E F G : Board} {l : Bool} {m n r : ℕ}

theorem stack_fit (ha : Fits n r A) (hb : Fits n r B) (hc : Fits n r C)
    (hd : Fits n r D) (he : Fits n r E) (hf : Fits n r F) (hg : Fits m r G) :
    Fits (layers l*n+m) r (stack l n A B C D E F G) := by
  have hs (i) (hi : i < layers l*n+m) : GoodRow (stack l n A B C D E F G) i r := by
    by_cases h : i < layers l*n
    · have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
      have ht : Fits n r (sliceRow (i/n) A B C D E F) := by
        unfold sliceRow; split_ifs <;> assumption
      exact (ht.good (Nat.mod_lt i hn)).copy (by simp only [stack,ite_eq_left h])
        (by simp only [stack,ite_eq_left h])
        (by simp only [stack]; unfold sliceRow; split_ifs <;> omega)
    · exact (hg.good (show i-layers l*n < m by omega)).copy
        (by simp only [stack,ite_eq_right h]) (by simp only [stack,ite_eq_right h])
        (by simp only [stack]; omega)
  exact ⟨fun i hi => (hs i hi).packed,fun i hi => (hs i hi).limit⟩

end Board
noncomputable section
variable {I K W : Type} [Fintype I] [Fintype K] [Fintype W]
    {p : Frame I} {q : Frame K} {r : Frame W}
    {A B C D E F G : Board} {l : Bool} {u : ℕ}
    {X Y Z L M N : Matrix I W ℝ} {P : Matrix K W ℝ} {a : ℝ}

theorem Near.stack (l : Bool)
    (ha : Near p r A u X a) (hb : Near p r B u Y a) (hc : Near p r C u Z a)
    (hd : Near p r D u L a) (he : Near p r E u M a) (hf : Near p r F u N a)
    (hg : Near q r G u P a) :
    Near (p.high q l) r (Board.stack l p.n A B C D E F G) u (fill l X Y Z L M N P) a := by
  refine ⟨stack_fit ha.fits hb.fits hc.fits hd.fits he.fits hf.fits hg.fits,ha.scale,?_⟩
  rintro (⟨t,i⟩|k) w
  · have hp : t.val*p.n+p.val i < layers l*p.n := comp_index t.isLt (p.bound i)
    have hv : Near p r (sliceRow t.val A B C D E F) u (slot t.val X Y Z L M N) a := by
      unfold sliceRow slot
      split_ifs <;> assumption
    simp only [Matrix.sub_apply,fill,of_apply,Sum.elim_inl,Board.mat,Frame.high,Frame.plus,
      Frame.times,Frame.ord,Board.stack,Frame.quotient (p.bound i),
      Nat.mul_add_mod_of_lt (p.bound i)]
    simp only [hp, ↓reduceIte]
    exact hv.close i w
  · have hp : ¬(layers l*p.n+q.val k < layers l*p.n) := by omega
    simp only [Matrix.sub_apply,fill,of_apply,Sum.elim_inr,Board.mat,Frame.high,Frame.plus,
      Frame.times,Frame.ord,Board.stack,Nat.add_sub_cancel_left]
    simp only [hp, ↓reduceIte]
    exact hg.close k w

end
end Theory.KitaevCut.Inset.Machine.Iron
