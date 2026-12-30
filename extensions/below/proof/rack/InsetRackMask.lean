import InsetRackTest

/-!
# Checking the parity masks on all lifted rows and all opposite columns
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Ends.Line.Rim
open Guard (Rows)
noncomputable section
open Ends.Basis KitaevCheck
variable {w : Lamp} {x y : Arch} {X : Rows} {z : Bool → Rows} {A : Board}
    {n : ℕ} {N : Type} [Fintype N] {s : Frame N}
    {T : N → Line.Triple (Fin x.n) (Fin y.n)}

namespace Links
def code (W i : ℕ) (v : ℝ) := ∃ b, matchBit W i b = true ∧ v = Coef.polarity b

theorem align {V W i j : ℕ} {v u : ℝ}
    (a : code V i v) (b : code W j u) (h : v*u = 1) :
    ((V >>> i)%2 == (W >>> j)%2) = true := by
  obtain ⟨t,ht,rfl⟩ := a
  obtain ⟨e,he,rfl⟩ := b
  have hh : t = e := by cases t <;> cases e <;> first | rfl | norm_num [Coef.polarity] at h
  subst e
  simp only [matchBit,beq_iff_eq] at ht he
  exact beq_iff_eq.mpr (ht.trans he.symm)

theorem high (hm : mask w x y = true) (i) :
    code w.high (x.big.val i) (x.model.system.tag i) := by
  simp only [mask,Bool.and_eq_true,every_eq] at hm
  rcases i with ⟨k,i⟩|j
  · refine ⟨_,hm.1.1.1 _ k.isLt _ i.isLt,?_⟩
    rw [Coef.polarity_flip]
    rfl
  · refine ⟨_,hm.1.1.2 _ (x.aux.bound j),?_⟩
    rw [Coef.polarity_flip]
    rfl

theorem low (hm : mask w x y = true) (j) :
    code w.low (y.small.extra.val j) (extraTag y.model.a j) := by
  simp only [mask,Bool.and_eq_true,every_eq] at hm
  rcases j with j|⟨b,j⟩
  · exact ⟨_,hm.1.2,rfl⟩
  · cases b
    · exact ⟨_,(hm.2 _ j.isLt).1,rfl⟩
    · refine ⟨_,(hm.2 _ j.isLt).2,?_⟩
      change -Coef.polarity (y.a.s.odd j) = Coef.polarity (!y.a.s.odd j)
      cases y.a.s.odd j <;> norm_num [Coef.polarity]

theorem Checked.tags (h : Checked w x y n X z A) :
    w.tags x.big y.small x.model.system y.model.a := by
  intro i j he
  have hk : y.small.extra.val j < width y.n := y.small.extra.bound j
  change ((w.high >>> ((x.big.val i*width y.n+y.small.extra.val j)/width y.n))%2 ==
    (w.low >>> ((x.big.val i*width y.n+y.small.extra.val j)%width y.n))%2) = true
  rw [Frame.quotient hk,Nat.mul_add_mod_of_lt hk]
  exact align (high h.signs i) (low h.signs j) he

end Links

end
end Theory.KitaevCut.Inset.Machine.Iron
