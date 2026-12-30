import InsetStrictGainEntries

/-!
# Matching the left branch and signal coefficients
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage (eps)
noncomputable section
variable {J : Joint} {x : Exact J.d} {r : Rate} {D : Data}

theorem fitLeft (h : Aligned J x) (a : Inspected ⟨J,r,true,false⟩ D) :
    Fits (J.d+3) D (inDir (J.d+2) r.rad r.limit) (x.outL r.rad)
      (mirror (x.AL r.rad)) (mirror (x.BL r.rad)) := by
  have hr : r.Good := a.good
  refine a.result (n := J.d+3) rfl ?_ ?_ ?_ ?_
  · refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j) j
    all_goals
      simp (disch := omega) only [inDir,Config.inCell,
        pair,extend_last,extend_old,Pi.zero_apply,Config.n,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_eq_left,ite_eq_right]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact r.price_near
      | with_reducible exact hr.minus_near
  · refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j) j
    all_goals
      simp (disch := omega) only [Exact.outL,Config.outCell,
        leading,across,pair,extend_last,extend_old,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_eq_left,ite_eq_right,
        Bool.true_and,
        beq_iff_eq]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact hr.pair_near h.mass
      | with_reducible exact out_near (h.a _)
  · refine fun k => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => ?_) k) k) k
    all_goals refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j) j
    all_goals
      simp (disch := omega) only [Exact.AL,Exact.matL,Config.compA,Config.edge,
        leading,across,pair,extend_last,extend_old,Pi.zero_apply,Config.n,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_false,ite_eq_left,ite_eq_right,
        Bool.true_and,Bool.false_and,Bool.not_true,Bool.false_eq_true,
        beq_iff_eq]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact one_near
      | with_reducible exact t_edge h hr _ _ _
      | with_reducible exact hr.lag_near
  · refine fun k => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => ?_) k) k) k
    all_goals refine fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j) j) j) j
    all_goals
      simp (disch := omega) only [Exact.BL,Exact.matL,Config.compB,Config.edge,Config.forced,
        leading,across,pair,extend_last,extend_old,Pi.zero_apply,Config.n,Config.d,
        Fin.val_last,Fin.val_castSucc,ite_true,ite_false,ite_eq_left,ite_eq_right,
        Bool.true_and,Bool.false_eq_true,
        Bool.and_eq_true,and_true,beq_iff_eq]
    all_goals
      first
      | with_reducible exact zero_near
      | with_reducible exact one_near
      | with_reducible exact hr.lag_near
      | with_reducible exact t_edge h hr _ _ _
      | with_reducible exact u_delay h hr _
      | with_reducible exact b_delay h hr _
      | with_reducible exact h.left_s hr _
      | with_reducible exact h.left_t _

end
end Theory.KitaevCut.Inset.Machine.StrictGain
