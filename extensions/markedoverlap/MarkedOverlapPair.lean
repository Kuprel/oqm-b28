import MarkedOverlapTest

/-!
# The mixed total between two distinct kernel vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment

open Turn

def mixed (x y : V n) (i : ℕ) : ℝ :=
  (mark n (x+y) i - mark n x i - mark n y i) / 2

def crossTotal (x y : V n) : ℝ := ∑ i ∈ Finset.range n, mixed x y i

theorem cross_formula (x y : V n) :
    2 * crossTotal x y = totalMark (x+y) - totalMark x - totalMark y := by
  simp only [crossTotal,mixed,← Finset.sum_div,Finset.sum_sub_distrib,totalMark]
  ring

theorem polarize (x y : V n) :
    base x y = x ⬝ᵥ (spin n n *ᵥ y) + 2 * crossTotal x y := by
  have e := decompose (x+y)
  have e₁ := decompose x
  have e₂ := decompose y
  have hb : base (x+y) (x+y) = base x x + base y y + 2 * base x y := by
    rw [two_mul,base_symm x y]
    conv_rhs => rhs; rhs; rw [base_symm y x]
    simp only [base,add_dotProduct,dotProduct_add,mulVec_add]
    ring
  rw [hb] at e
  unfold BondMoment.slope at e e₁ e₂
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    symm_dot (OneField.symm n n) y x,dotProduct_comm _ x] at e
  linarith only [e,e₁,e₂,cross_formula x y]

theorem pair_mark (ht : 0 < t) (ha : 0 < a)
    (hu : Good (D t n) u 0) (hv : Good (D a n) v 0) :
    base u v = Kink.edge u v + 2 * crossTotal u v := by
  have h := MirrorSite.cross (Nat.zero_le n) u v
  rw [OneField.first,Nat.sub_zero,ReflectCut.fixed ht hu,ReflectCut.fixed ha hv] at h
  rw [polarize,← h]
  rfl

theorem edge_pos (x y : V n) (hx : ∀ z, 0 < x z) (hy : ∀ z, 0 < y z) :
    0 < Kink.edge x y := by
  cases n with
  | zero => rw [edge_zero]; exact mul_pos (hx _) (hy _)
  | succ n =>
    rw [edge_more]
    exact add_pos (Finset.sum_pos (fun _ _ => mul_pos (hx _) (hy _)) Finset.univ_nonempty)
      (Finset.sum_pos (fun _ _ => mul_pos (hx _) (hy _)) Finset.univ_nonempty)

theorem disjoint (ht : 0 < t) (hu : Good (D t n) u 0) (hv : Good (D a n) v 0)
    (hne : t ≠ a) : base u v = 0 := by
  have e := pairing ht hu a v
  rw [kernel hv,dotProduct_zero,zero_add] at e
  have z := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
  have f := pairing ht hu 0 v
  rw [z,mul_zero,add_zero] at f
  rw [base,f,neg_zero]

theorem forced (ht : 0 < t) (ha : 0 < a)
    (hu : Good (D t n) u 0) (hv : Good (D a n) v 0) (hne : t ≠ a) :
    2 * crossTotal u v = -Kink.edge u v ∧ crossTotal u v < 0 ∧
      ∃ i < n, mixed u v i < 0 := by
  have e := disjoint ht hu hv hne
  rw [pair_mark ht ha hu hv] at e
  have hz := edge_pos u v (hu.pos (site ht n).neg (site ht n).conn)
    (hv.pos (site ha n).neg (site ha n).conn)
  have h : crossTotal u v < 0 := by linarith only [hz,e]
  refine ⟨by linarith only [e],h,?_⟩
  by_contra! hf
  exact h.not_ge (Finset.sum_nonneg fun i hi => hf i (Finset.mem_range.mp hi))

theorem single_pair (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      ∀ u v, Good (D t n) u 0 → Good (D (firstRoot n) n) v 0 →
        -Kink.edge u v < 2 * crossTotal u v) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨n,ok,t,hi,ht,u,hu,-⟩ := (h.and_eventually (necessary hp fail)).exists
  obtain ⟨ha,hd⟩ := (firstRoot_least n).1
  obtain ⟨v,hv⟩ := root_witness ha hd
  exact (forced ht ha hu hv hi.1.ne').1.not_gt (ok t hi u v hu hv)

end
end Theory.KitaevCut.MarkedOverlap
