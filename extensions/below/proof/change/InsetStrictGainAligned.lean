import InsetStrictGainCoordinates

/-!
# Precision of the combined coordinates
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Guard Matrix Finset
open Machine.StrictStorage (full twice)
noncomputable section

structure Aligned (J : Joint) (x : Exact J.d) : Prop where
  a : ∀ i, |x.a i - full (J.a i)| ≤ 1/2^180
  b : ∀ i, x.b i = full (J.b i)
  p : ∀ i, |x.p i - full (J.p i)| ≤ 1/2^180
  q : ∀ i, |x.q i - full (J.q i)| ≤ 1/2^180
  u : ∀ i, x.u i = twice (J.u i)
  T : ∀ e i j, x.T e i j = (J.T e i j:ℝ)/2^84
  mass : |x.mass - twice J.mass| ≤ 1/2^180

namespace Joint
variable {J : Joint} {L K : Proposal} (h : Accepted J.w.s J.n L) (g : Accepted J.v.s J.m K)

theorem ideal_a (hz : StrictRun.Checked J.w.s J.n J.w.t) (i : Fin J.d) :
    |(J.ideal h g).a i - full (J.a i)| ≤ 1/2^232 := by
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i
  · intro j
    simp only [ideal,Fin.append_left,a,Fin.val_castAdd,j.isLt,ite_true]
    exact StrictStorage.trial_a hz j
  · intro j
    simp [ideal,a,Fin.append_right,Dyadic.Data.u,full]
    norm_num
    rw [show _ - _ = (0:ℝ) by ring]
    norm_num

theorem ideal_b (i : Fin J.d) :
    (J.ideal h g).b i = full (J.b i) := by
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i
  · intro j
    simp only [ideal,Fin.append_left,b,Fin.val_castAdd,j.isLt,ite_true]
    exact (StrictStorage.trial_b J.w j).symm
  · intro j
    simp [ideal,b,Fin.append_right,Dyadic.Data.v,full]
    ring

theorem ideal_p (hz : StrictRun.Checked J.w.s J.n J.w.t) (hv : J.v.Valid J.m)
    (i : Fin J.d) : |(J.ideal h g).p i - full (J.p i)| ≤ 1/2^180 := by
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i
  · intro j
    simp only [ideal,Fin.append_left,p,Fin.val_castAdd,j.isLt,ite_true]
    exact StrictRun.close_row h hz j
  · intro j
    simp only [ideal,p,Fin.append_right,Fin.val_natAdd,Nat.not_lt.mpr (Nat.le_add_right _ _),
      ite_false,Nat.add_sub_cancel_left,Pi.neg_apply,full,Int.cast_neg,neg_div,neg_sub_neg]
    rw [abs_sub_comm]
    exact hv.row_close g j

theorem ideal_q (hz : StrictRun.Checked J.w.s J.n J.w.t) (hv : J.v.Valid J.m)
    (i : Fin J.d) : |(J.ideal h g).q i - full (J.q i)| ≤ 1/2^180 := by
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i
  · intro j
    simp only [ideal,Fin.append_left,q,Fin.val_castAdd,j.isLt,ite_true]
    exact StrictRun.close_col h hz j
  · intro j
    simp only [ideal,q,Fin.append_right,Fin.val_natAdd,Nat.not_lt.mpr (Nat.le_add_right _ _),
      ite_false,Nat.add_sub_cancel_left]
    exact hv.col_close g j

theorem ideal_out (hr : StrictStorage.Ready J.w J.n) (i : Fin J.d) :
    (J.ideal h g).u i = twice (J.u i) := by
  rw [ideal_u]
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i
  · intro j
    simp only [Fin.append_left,u,Fin.val_castAdd,j.isLt,ite_true]
    exact (hr.u j).symm
  · intro j
    simp [u,Fin.append_right,odd_product]

theorem ideal_mass (hz : StrictRun.Checked J.w.s J.n J.w.t) :
    |(J.ideal h g).mass - twice J.mass| ≤ 1/2^180 := by
  rw [Exact.mass,dotProduct,mass,StrictStorage.twice_total J.d J.a J.b,← Finset.sum_sub_distrib]
  have hn : J.d ≤ 2^13 := by have := h.size;have := g.size;unfold d;omega
  refine le_trans (StrictStorage.sum_control (ε := 1/2^232) (by simpa using hn) ?_ (by positivity))
    (by norm_num)
  intro i
  rw [← ideal_b h g,_root_.mul_comm (full (J.a i.val)),_root_.mul_comm _ ((ideal J h g).b i),
    ← _root_.mul_sub,abs_mul]
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i
  · intro j
    apply mul_le_of_le_one_left (abs_nonneg _) ?_ |>.trans
    · exact ideal_a h g hz _
    · simp only [ideal,Fin.append_left]
      exact (hz.vector j).2.2.2
  · intro j
    simp [ideal,a,Fin.append_right,Dyadic.Data.u,full]
    norm_num
    rw [show _ - _ = (0:ℝ) by ring]
    norm_num

theorem aligned (hz : StrictRun.Checked J.w.s J.n J.w.t) (hv : J.v.Valid J.m)
    (hr : StrictStorage.Ready J.w J.n) : Aligned J (J.ideal h g) where
  a i := (ideal_a h g hz i).trans (by norm_num)
  b := ideal_b h g
  p := ideal_p h g hz hv
  q := ideal_q h g hz hv
  u := ideal_out h g hr
  T := ideal_T J h g
  mass := ideal_mass h g hz

end Joint
end
end Theory.KitaevCut.Inset.Machine.StrictGain
