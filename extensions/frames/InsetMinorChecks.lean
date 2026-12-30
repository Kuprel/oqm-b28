import InsetMinorCore

/-!
# Decoding the checks on the packed arrays
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Guard KitaevCheck Finset
abbrev X := Fin 496
abbrev Y := Fin 492

variable {v : ListData}

theorem Accepted.first (h : Accepted v) (i : X) :
    ((∀ j < 496, rowsE v i j = true) ∧ (∀ j < 492, rowsT v i j = true)) ∧
    (∀ j < 496, (timesC v i j).natAbs ≤ 400*2^170) := by
  have a := h i i.isLt
  simp only [packet,Bool.and_eq_true,every_eq,decide_eq_true_eq] at a
  exact a.1

theorem Accepted.last (h : Accepted v) (i : Y) :
    (∀ j < 492, rowsF v i j = true) ∧ (∀ j < 496, products v i j = true) := by
  have a := h i (lt_trans i.isLt (show 492 < 496 by decide))
  simp only [packet,Bool.and_eq_true,every_eq,ite_eq_left i.isLt] at a
  exact a.2

theorem Accepted.E (h : Accepted v) (i j : X) :
    (((digit (v.e i) j < 2*bias ∧ (rev 496 (v.e i) j).natAbs ≤ 2^128) ∧
    rev 496 (v.e i) j = rev 496 (v.e j) i) ∧ digit (v.c i) j < 2*bias) ∧
    elem (v.c i) j = rev 496 (v.rc i) j := by
  simpa only [rowsE,safe,Bool.and_eq_true,decide_eq_true_eq] using
    (h.first i).1.1 j j.isLt

theorem Accepted.T (h : Accepted v) (i : X) (j : Y) :
    (((digit (v.t i) j < 2*bias ∧ (elem (v.t i) j).natAbs ≤ 2^112) ∧
      elem (v.t i) j = rev 492 (v.rt i) j) ∧ digit (v.w i) j < 2*bias) ∧
      (rev 492 (v.w i) j).natAbs ≤ 2^120 := by
  simpa only [rowsT,safe,Bool.and_eq_true,decide_eq_true_eq] using
    (h.first i).1.2 j j.isLt

theorem Accepted.F (h : Accepted v) (i j : Y) :
    (digit (v.f i) j < 2*bias ∧ (elem (v.f i) j).natAbs ≤ 2^128) ∧
      elem (v.f i) j = elem (v.f j) i := by
  simpa only [rowsF,safe,Bool.and_eq_true,decide_eq_true_eq] using
    (h.last i).1 j j.isLt

theorem Accepted.KE (h : Accepted v) (i : Y) (j : X) :
    (digit (v.k i) j < 2*bias ∧ (timesE v i j).natAbs ≤ 2^107) ∧
    (timesF v i j).natAbs ≤ 2^97 := by
  simpa only [products,safe,Bool.and_eq_true,decide_eq_true_eq] using
    (h.last i).2 j j.isLt

theorem reverse_safe {d x y : ℕ} (hx : ∀ j : Fin d, digit x j < 2*bias)
    (h : ∀ j : Fin d, elem x j = rev d y j) : ∀ j < d, digit y j < 2*bias := by
  intro j hj
  let k : Fin d := ⟨d-1-j,by omega⟩
  have a := h k
  have hk : d-1-k.val=j := by simp only [k];omega
  rw [rev,hk,elem,elem] at a
  have := hx k
  omega

theorem packed {d x y : ℕ} (hp : 0 < d) (hd : d ≤ 2048)
    (hx : ∀ j : Fin d, digit x j < 2*bias)
    (hy : ∀ j : Fin d, digit y j < 2*bias) :
    dot d x y = ∑ j : Fin d, elem x j * rev d y j := by
  rw [dot_eq hp hd (fun j hj => hx ⟨j,hj⟩) (fun j hj => hy ⟨j,hj⟩),
    ← Fin.sum_univ_eq_sum_range]
  rfl

end Theory.KitaevCut.Inset.Machine.Minor
