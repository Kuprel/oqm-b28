import InsetDirectGrades
import InsetDirectLimit

/-!
# Transferring the even overlap bound to an odd lower bound

We test the adjoint against finite even truncations. The first metric
bound and the left-filter estimate then give m/4 minus the overlap error.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Galerkin Transfer
noncomputable section

variable {r d m p : ℝ} {v : Series} {A U Y : Transfer.Symbol}

theorem conjugate (hr : 1 < r) (hd : 0 ≤ d)
    (ra : Regular r A.act) (ru : Regular r U.act) (ry : Regular r Y.act)
    (sa : Symmetric r A.act) (su : Symmetric r U.act) (sy : Symmetric r Y.act)
    (ht : LinkError r d A U Y)
    (hv : Weighted r v) (hw : Step (mask cutGate (Y.act (U.act v)))) :
    amp r (mask cutGate (Y.act (U.act v))) ≤ amp r (A.act v) + d * amp r v := by
  have hh : 0 < r := by linarith
  have hu := ru.stay hr hv
  have hy := ry.stay hr hu
  have he := (regular_mask hh cutGate).stay hr hy
  refine by_dual hr he hw (add_nonneg (amp_nonneg _ _) (mul_nonneg hd (amp_nonneg _ _))) ?_
  intro j z hz hs
  have zf := hz.weighted r
  have e := (abs_le.mp (pair_abs (amp_ball hv) (ht.bound hh.le hz hs))).1
  rw [pair_sub hv (ra.stay hr zf) (ru.stay hr (ry.stay hr zf)),← ra.sym hr sa hv zf] at e
  rw [clean _ _ hs.empty,ry.sym hr sy hu zf,ru.sym hr su hv (ry.stay hr zf)]
  linarith only [e,pair_bound (amp_ball (ra.stay hr hv)) (amp_ball zf)]

theorem bottom (hr : 1 < r) (hu : Regular r U.act) (hw : Window r m p U.act)
    (hv : Weighted r v) : m * amp r v ≤ amp r (U.act v) := by
  have hh := (hu.window hr hw hv).1
  rw [pair_self hv] at hh
  have hz := hh.trans (pair_bound (amp_ball (hu.stay hr hv)) (amp_ball hv))
  rcases (amp_nonneg r v).eq_or_lt with h|h
  · rw [← h]
    simpa using amp_nonneg r (U.act v)
  apply le_of_mul_le_mul_right _ h
  linarith only [hz]

theorem lower (hr : 1 < r) (hd : 0 ≤ d)
    (ra : Regular r A.act) (ru : Regular r U.act) (ry : Regular r Y.act)
    (sa : Symmetric r A.act) (su : Symmetric r U.act) (sy : Symmetric r Y.act)
    (ht : LinkError r d A U Y) (hw : Window r m p U.act)
    (gy : Gap r Y.act) (ey : Exchanges (fun x => mask cutGate (Y.act x)))
    (hv : Weighted r v) (he : grade (U.act v) = -U.act v) :
    (m/4 - d) * amp r v ≤ amp r (A.act v) := by
  have hh : 0 < r := by linarith
  have hu := ru.stay hr hv
  have hy := ry.stay hr hu
  have hm := regular_mask hh cutGate
  have hs := (hm.comp ry).step hr ey hu he
  have h0 : U.act v [] = 0 := by
    have e := congrFun he []
    rw [grade_nil,Pi.neg_apply] at e
    linarith
  have h := gap_limit hr ry gy hu h0
  rw [← remove hy,pair_self hu,pair_self (hm.stay hr hy)] at h
  have hl : amp r (U.act v) / 4 ≤ amp r (mask cutGate (Y.act (U.act v))) := by
    apply le_of_sq_le_sq _ (amp_nonneg _ _)
    linarith only [h]
  have a := conjugate hr hd ra ru ry sa su sy ht hv hs
  linarith only [bottom hr ru hw hv,hl,a]

end
end Theory.KitaevCut.Inset.Machine.Odd
