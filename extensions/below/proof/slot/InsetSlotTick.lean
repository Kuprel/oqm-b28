import InsetSlotPlan

/-!
# Coordinate forms and the parity of the visible triple
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot
open Shell Ends.Line Matrix
noncomputable section

abbrev Center := Triple (Fin 26) (Fin 38)
def get (c : Center) (k : ℕ) := if k = 0 then c.x else c.z (k == 2)
def sample (c : Center) (r : ℕ) :=
  get c (r/988%3) ⟨r/38%26,by omega⟩ ⟨r%38,by omega⟩

variable {a b : Side} {i j k r : ℕ} {c : Center}
def permits (a b : Side) (c : Center) := c.Fit (a.basis 26) (b.basis 38)

theorem pos_lt (hk : k < 3) (hi : i < 26) (hj : j < 38) : pos k i j < 2964 := by
  unfold pos; omega

theorem sample_pos (c : Center) (hk : k < 3) (hi : i < 26) (hj : j < 38) :
    sample c (pos k i j) = get c k ⟨i,hi⟩ ⟨j,hj⟩ := by
  unfold sample
  simp only [pos,show ((k*26+i)*38+j)/988%3 = k by omega,
    show ((k*26+i)*38+j)/38%26 = i by omega,show ((k*26+i)*38+j)%38 = j by omega]

theorem tick_ok (a b : Side) (hk : k < 3) (hi : i < 26) (hj : j < 38) :
    (tick a b k i j).valid 2964 := by
  unfold tick
  split
  · exact Form.pos_ok (pos_lt hk hi hj)
  · exact Form.nil_ok _

theorem permits.parity (h : permits a b c) (hk : k < 3) (i : Fin 26) (j : Fin 38)
    (hn : get c k i j ≠ 0) : oddAt a b i j = (k == 2) := by
  have ht : (a.basis 26).tag i * (b.basis 38).tag j = if k = 2 then -1 else 1 := by
    interval_cases k
    · exact h.center i j hn
    · exact h.zero i j hn
    · exact h.one i j hn
  simp only [Side.basis] at ht
  unfold oddAt
  cases he : a.odd i <;> cases hf : b.odd j <;> by_cases heq : k = 2 <;>
    norm_num [he,hf,heq] at ht <;> norm_num [heq]

theorem permits.tick_eq (h : permits a b c) (hk : k < 3) (hi : i < 26) (hj : j < 38) :
    (tick a b k i j).run 2964 (sample c) = get c k ⟨i,hi⟩ ⟨j,hj⟩ := by
  unfold tick
  split
  · rw [Form.run_pos _ _ (pos_lt hk hi hj),sample_pos c hk hi hj]
  · rw [Form.run_nil]
    by_contra hn
    have he := h.parity hk ⟨i,hi⟩ ⟨j,hj⟩ (Ne.symm hn)
    simp [he] at *

theorem coord_ok (a b : Side) (r : ℕ) : (coord a b r).valid 2964 :=
  tick_ok _ _ (by omega) (by omega) (by omega)

theorem permits.coord_eq (h : permits a b c) (r : ℕ) :
    (coord a b r).run 2964 (sample c) = sample c r :=
  h.tick_eq (by omega) (by omega) (by omega)

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot
