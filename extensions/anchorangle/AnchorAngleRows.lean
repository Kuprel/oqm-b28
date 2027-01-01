import AnchorAnglePositive

/-! Each row of the normalized dual matrix is an ordinary Walsh row up to scale. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorAngle
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

theorem branches (n : ℕ) (i : Cube (n+1)) :
    ∃ k : Cube n, (∀ u, dup n u i = u k) ∧
      ((∀ u : V n, alt u i = u k) ∨ (∀ u : V n, alt u i = -u k)) := by
  induction n with
  | zero =>
    refine ⟨(), fun _ => rfl, ?_⟩
    rcases i with ⟨⟩|⟨⟩
    · left
      exact fun u => congrFun (alo0 u) ()
    · right
      exact fun u => congrFun (ahi0 u) ()
  | succ n ih =>
    rcases i with j|j
    · obtain ⟨k,h,p⟩ := ih j
      refine ⟨Sum.inl k,fun u => h (lo u),?_⟩
      rcases p with p|p
      · left
        exact fun u => (congrFun (alo u) j).trans (p (lo u))
      · right
        exact fun u => (congrFun (alo u) j).trans (p (lo u))
    · obtain ⟨k,h,p⟩ := ih j
      refine ⟨Sum.inr k,fun u => h (hi u),?_⟩
      rcases p with p|p
      · right
        exact fun u => (congrFun (ahi u) j).trans (congrArg Neg.neg (p (hi u)))
      · left
        intro u
        have a := congrFun (ahi u) j
        rw [Pi.neg_apply,p,neg_neg] at a
        exact a

theorem act (n : ℕ) (u : V (n+1)) (i : Cube n) :
    (PartialBasis.had (n+1) *ᵥ u) (Sum.inl i) =
      (PartialBasis.had n *ᵥ lo u) i + (PartialBasis.had n *ᵥ hi u) i ∧
    (PartialBasis.had (n+1) *ᵥ u) (Sum.inr i) =
      (PartialBasis.had n *ᵥ lo u) i - (PartialBasis.had n *ᵥ hi u) i := by
  erw [PartialBasis.had,fromBlocks_mulVec]
  simp only [neg_mulVec,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem row_map (n : ℕ) (j : Cube n) :
    ∃ i, ∀ u : V n, walsh n u j = f^n * (PartialBasis.had n *ᵥ u) i := by
  induction n with
  | zero =>
    refine ⟨j,fun u => ?_⟩
    simp [walsh,PartialBasis.had]
  | succ n ih =>
    obtain ⟨k,hx,hy⟩ := branches n j
    obtain ⟨i,h⟩ := ih k
    rcases hy with hy|hy
    · refine ⟨Sum.inl i,fun u => ?_⟩
      rw [walsh,Pi.smul_apply,smul_eq_mul,Pi.add_apply,hx,hy,h,h,(act n u i).1,pow_succ]
      ring
    · refine ⟨Sum.inr i,fun u => ?_⟩
      rw [walsh,Pi.smul_apply,smul_eq_mul,Pi.add_apply,hx,hy,h,h,(act n u i).2,pow_succ]
      ring

theorem rows (n : ℕ) (j : Cube n) :
    ∃ i, ∀ k, W n j k = f^n * PartialBasis.had n i k := by
  obtain ⟨i,h⟩ := row_map n j
  refine ⟨i,fun k => ?_⟩
  have e := h (Pi.single k 1)
  rw [← apply_W,mulVec_single_one,mulVec_single_one] at e
  exact e

theorem had_vacuum (n : ℕ) (j : Cube n) : PartialBasis.had n (vac n) j = 1 := by
  induction n with
  | zero =>
    have e : j = vac 0 := Subsingleton.elim (α := Unit) _ _
    rw [e,PartialBasis.had,Matrix.one_apply_eq]
  | succ n ih =>
    rcases j with j|j
    · erw [vac,PartialBasis.had,fromBlocks_apply₁₁,ih]
    · erw [vac,PartialBasis.had,fromBlocks_apply₁₂,ih]

end
end Theory.KitaevCut.AnchorAngle
