import InsetPadNear

/-!
# Running offsets of the base and terminal blocks
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Board Ends Ends.Line Ends.Line.Rim
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (p : Frame I) (q : Frame K) (l : Bool)

theorem Frame.loc_pick (t : ℕ) (ht : t < layers l) :
    Loc p (p.high q l) (t*p.n) (Rim.pick l t) := by
  constructor
  · change t*p.n+p.n ≤ layers l*p.n+q.n
    rw [← Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_add_right _ _)
  intro i j
  have hv : (p.high q l).val (Sum.inl (⟨t,ht⟩,i)) = t*p.n+p.val i := rfl
  rw [← hv]
  simp only [(p.high q l).inj.eq_iff,Rim.pick,dite_eq_left ht,of_apply]

theorem Frame.loc_far :
    Loc q (p.high q l) (layers l*p.n) (Rim.far l) := by
  refine ⟨le_rfl,fun i j => ?_⟩
  have hv : (p.high q l).val (Sum.inr i) = layers l*p.n+q.val i := rfl
  rw [← hv]
  simp only [(p.high q l).inj.eq_iff,Rim.far,of_apply]

theorem Frame.loc_low : Loc p (p.high q l) 0 (route l).low := by
  have ht := p.loc_pick q l 0 (by cases l <;> decide)
  rw [Nat.zero_mul] at ht
  exact ht

theorem Frame.loc_front : Loc p (p.high q l) (3*p.n) (route l).front :=
  p.loc_pick q l 3 (by cases l <;> decide)

theorem Frame.loc_ap (d : Bool) :
    Loc p (p.high q l) ((if d then 2 else 1)*p.n) ((route l).ap d) :=
  p.loc_pick q l _ (by cases l <;> cases d <;> decide)

theorem Frame.loc_edge (d : Bool) (h : l ∨ d) :
    Loc p (p.high q l) ((if d then 4 else 5)*p.n) ((route l).edge d) :=
  p.loc_pick q l _ (by cases l <;> cases d <;> simp_all [layers])

theorem Frame.loc_rear : Loc q (p.high q l) (layers l*p.n) (route l).rear :=
  p.loc_far q l

end
end Theory.KitaevCut.Inset.Machine.Iron
