import InsetStrictGainEntries

/-!
# Matching the right branch and signal coefficients
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage (eps)
noncomputable section
variable {J : Joint} {x : Exact J.d} {r : Rate} {D : Data}

theorem fitRight (f : Bool) (h : Aligned J x) (a : Inspected ⟨J,r,false,f⟩ D) :
    Fits (J.d+2) D (inDir (J.d+1) r.rad r.limit) x.outR
      (mirror (x.AR r.rad)) (mirror (x.BR r.rad f)) := by
  have hr : r.Good := a.good
  refine a.result (n := J.d+2) rfl ?_ ?_ ?_ ?_
  · refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j
    all_goals
      simp (disch := omega) only [inDir,Config.inCell,
        pair,extend_last,extend_old,Pi.zero_apply,Config.n,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_false,ite_eq_left,ite_eq_right,
        Bool.false_eq_true]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact r.price_near
      | with_reducible exact hr.minus_near
  · refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j
    all_goals
      simp (disch := omega) only [Exact.outR,Config.outCell,
        along,pair,extend_last,extend_old,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_false,ite_eq_left,ite_eq_right,
        Bool.false_and,Bool.false_eq_true]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact b_output h _
  · refine fun k => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => ?_) k) k
    all_goals refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j
    all_goals
      simp (disch := omega) only [Exact.AR,Exact.matR,Config.compA,Config.edge,
        along,pair,extend_last,extend_old,Pi.zero_apply,Config.n,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_false,ite_eq_left,ite_eq_right,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.false_eq_true,
        beq_iff_eq]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact one_near
      | with_reducible exact t_edge h hr _ _ _
      | with_reducible exact hr.delay_near (h.a _)
  · refine fun k => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => ?_) k) k
    all_goals refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j
    all_goals
      simp (disch := omega) only [Exact.BR,Exact.matR,Config.compB,Config.edge,Config.forced,
        along,pair,extend_last,extend_old,Pi.zero_apply,Config.n,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_false,ite_eq_left,ite_eq_right,
        Bool.false_and,Bool.false_eq_true,
        Bool.and_eq_true,and_true,beq_iff_eq]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact one_near
      | with_reducible exact hr.lag_near
      | with_reducible exact t_edge h hr _ _ _
      | with_reducible exact h.right_s hr f _
      | with_reducible exact h.right_t f _

end
end Theory.KitaevCut.Inset.Machine.StrictGain
