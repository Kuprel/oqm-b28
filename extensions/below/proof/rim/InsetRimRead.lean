import InsetRimSpec

/-!
# Projections of the realized system
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix
noncomputable section
variable {I K W : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {l : Bool}

theorem low_fill (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) :
    (route (I := I) (K := K) l).low * fill l A B C D E F G = A :=
  proj 0 (by cases l <;> decide) A B C D E F G

theorem ap_fill (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) (d : Bool) :
    (route (I := I) (K := K) l).ap d * fill l A B C D E F G = if d then C else B := by
  cases d
  · exact proj 1 (by cases l <;> decide) A B C D E F G
  · exact proj 2 (by cases l <;> decide) A B C D E F G

theorem front_fill (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) :
    (route (I := I) (K := K) l).front * fill l A B C D E F G = D :=
  proj 3 (by cases l <;> decide) A B C D E F G

theorem edge_fill (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) (d : Bool) (h : l ∨ d) :
    (route (I := I) (K := K) l).edge d * fill l A B C D E F G = if d then E else F := by
  cases d
  · exact proj 5 (by cases l <;> simp_all [layers]) A B C D E F G
  · exact proj 4 (by cases l <;> decide) A B C D E F G

theorem rear_fill (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) :
    (route (I := I) (K := K) l).rear * fill l A B C D E F G = G := far_fill A B C D E F G

omit [Fintype K] [DecidableEq K] [DecidableEq I] in
theorem initial_vec (X : Matrix W I ℝ) (a : Basis I) (j : W) :
    (X *ᵥ a.seed) j = (X*a.initial) j () := rfl

namespace Spec
variable (z : Spec I K)
theorem launch_low : z.side.route.low * z.system.initial = z.a.initial := by
  simp only [side,system,launch,low_fill]

theorem shift_low (d : Bool) :
    z.side.route.low * z.system.trans d = z.a.trans d * z.side.route.low := by
  simp only [side,system,shift,low_fill]

theorem start : z.side.Start := by
  constructor
  · funext i
    exact congrArg (fun X => X i ()) z.launch_low
  · intro d
    funext i
    rw [initial_vec]
    simp only [side,system,launch,ap_fill,ite_self,Matrix.zero_apply,Pi.zero_apply]
  · funext i
    rw [initial_vec,initial_vec]
    simp only [side,system,launch,front_fill,SideData.mu,U]
  · intro d
    funext i
    rw [initial_vec]
    by_cases h : z.l ∨ d
    · simp only [side,system,launch,edge_fill _ _ _ _ _ _ _ d h,ite_self,
        Matrix.zero_apply,Pi.zero_apply]
    have h0 : ∀ (l d : Bool), ¬(l ∨ d) →
        (route (I := I) (K := K) l).edge d = 0 := by
      intro l d hn
      cases l <;> cases d <;> simp at hn
      exact pick_none I K
    simp only [side,h0 _ _ h,Matrix.zero_mul,Matrix.zero_apply,Pi.zero_apply]
  · funext k
    rw [initial_vec,initial_vec]
    simp only [side,system,launch,rear_fill,SideData.coeff,V]

theorem mask_vec (x : High z.l I K → ℝ) :
    z.mask *ᵥ x = if z.l then z.side.trim0 x else z.side.swap0 x := by
  simp only [mask,side,SideData.trim0,SideData.swap0]
  split <;> simp only [← mulVec_mulVec,add_mulVec]

theorem step (x : High z.l I K → ℝ) (d : Bool) : z.side.Update z.l z.e x d := by
  constructor
  · rw [mulVec_mulVec]
    simp only [side,system,shift,low_fill]
    exact (mulVec_mulVec ..).symm
  · intro k
    rw [mulVec_mulVec]
    cases d <;> cases k <;>
      simp only [side,system,shift,ap_fill,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
        zero_mulVec]
  · rw [mulVec_mulVec]
    simp only [side,system,shift,front_fill,extension]
    simp only [add_mulVec,← mulVec_mulVec,
      impulse_vec,SideData.mu,U,side,system]
  · intro k hk
    rw [mulVec_mulVec]
    simp only [side,system,shift,edge_fill _ _ _ _ _ _ _ k hk]
    cases d <;> cases k <;>
      simp only [↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,zero_mulVec,mask_vec,side,system]
  · rw [mulVec_mulVec]
    simp only [side,system,shift,rear_fill]
    simp only [add_mulVec,← mulVec_mulVec,SideData.coeff,V]

end Spec
end
end Theory.KitaevCut.Inset.Ends.Line.Rim
