import InsetStrictStoreAuxiliary

/-!
# Support of the two letters for the rounded model
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
noncomputable section

variable {d : Source} {n : ℕ}

theorem trial_move (d : Source) (t : Bool) (i j : Fin n) :
    (trial d n).T t i j =
    if (d.s.odd i ^^ d.s.odd j) = t then full (trans d i j) else 0 := trans_eq d t i j

theorem Ready.support (h : Ready d n) (t : Bool) (i j : Site n)
    (he : (StrictStorage.odd d.s (address i) ^^ StrictStorage.odd d.s (address j)) ≠ t) :
    edge (trial d n) eps t i j = 0 := by
  cases t <;> cases i <;> cases j <;>
    simp_all [address,StrictStorage.odd,edge,trial_move]
  · exact (h.odd he).2.2.1
  · exact h.even he
  · exact (h.odd he).2.2.2
  · exact Or.inr (h.mixed he)
  · exact (h.odd he).2.2.1

def merge (z : Values n) (i j : Site n) :=
  edge z eps false i j + edge z eps true i j

theorem Ready.read (h : Ready d n) (t : Bool) (i j : Site n) :
    edge (trial d n) eps t i j =
    if (StrictStorage.odd d.s (address i) ^^ StrictStorage.odd d.s (address j)) = t
    then merge (trial d n) i j else 0 := by
  split <;> rename_i he
  · cases t
    · simp [merge,h.support true i j (by simp [he])]
    · simp [merge,h.support false i j (by simp [he])]
  · exact h.support _ _ _ he

theorem add_T (d : Source) (i j : Fin n) :
    (trial d n).T false i j + (trial d n).T true i j = full (trans d i j) := by
  rw [trial_move,trial_move]
  cases (d.s.odd i ^^ d.s.odd j) <;> simp

theorem signed_T (d : Source) (i j : Fin n) :
    (trial d n).T false i j + -(trial d n).T true i j =
      if d.s.odd i = d.s.odd j then full (trans d i j) else -full (trans d i j) := by
  rw [trial_move,trial_move]
  cases d.s.odd i <;> cases d.s.odd j <;> simp

theorem weighted_T (d : Source) (i j : Fin n) :
    eps*(trial d n).T false i j + -(eps+2)*(trial d n).T true i j =
      if d.s.odd i = d.s.odd j then eps*full (trans d i j) else -(eps+2)*full (trans d i j) := by
  rw [trial_move,trial_move]
  cases d.s.odd i <;> cases d.s.odd j <;> simp

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
