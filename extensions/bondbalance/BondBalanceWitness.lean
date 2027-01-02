import BondBalancePlane

/-! Two endpoint inequalities at the original zero suffice to exclude a weaker zero. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
def residual (t z a b : ℝ) (i : ℕ) (u w : V n) : V n :=
  (pencil t n i)ᵀ *ᵥ w - z • w + a • (skip n i *ᵥ u) + b • (skip n i *ᵥ (rot n i *ᵥ u))

def witness (t l : ℝ) (i : ℕ) (u : V n) : Prop :=
  ∃ (w : V n) (a b c d : ℝ), (∀ x, 0 ≤ residual t l a b i u w x) ∧
    (∀ x, 0 ≤ residual t 1 c d i u w x) ∧
    (∃ x, 0 < residual t l a b i u w x ∨ 0 < residual t 1 c d i u w x)

theorem residual_dot (ht : 0 < t) (hh : 0 < h) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (hz : u ⬝ᵥ (skip n i *ᵥ v) = 0)
    (w : V n) (z a b : ℝ) :
    v ⬝ᵥ residual t z a b i u w = (h-z)*(v ⬝ᵥ w) := by
  have e := vanishing ht hh hu hv
  rw [symm_dot (skip_symm n i),cross] at e
  have f : (rot n i *ᵥ u) ⬝ᵥ (skip n i *ᵥ v) = 0 := by
    rw [mulVec_mulVec,commute,← mulVec_mulVec] at e
    rw [symm_dot (skip_symm n i)]
    exact neg_eq_zero.mp e
  have m : v ⬝ᵥ ((pencil t n i)ᵀ *ᵥ w) = h*(v ⬝ᵥ w) := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,eigenvalue hv,
      smul_dotProduct,smul_eq_mul]
  rw [residual,dotProduct_add,dotProduct_add,dotProduct_sub,m,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,symm_dot (skip_symm n i) v u,
    symm_dot (skip_symm n i) v (rot n i *ᵥ u),dotProduct_comm _ u,
    dotProduct_comm _ (rot n i *ᵥ u),hz,f]
  simp [smul_eq_mul,sub_mul]

theorem at_zero (vp : ∀ x, 0 < v x) (nw : ∀ x, 0 ≤ w x)
    (e : v ⬝ᵥ w = 0) (x : Cube n) : ¬ 0 < w x := by
  intro pos
  have g : 0 < v ⬝ᵥ w := Finset.sum_pos' (fun j _ => mul_nonneg (vp j).le (nw j))
    ⟨x,mem_univ x,mul_pos (vp x) pos⟩
  exact g.ne' e

theorem exclude (ht : 0 < t) (hh : 0 < h) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (vp : ∀ x, 0 < v x)
    (hz : u ⬝ᵥ (skip n i *ᵥ v) = 0) {l : ℝ} (hl : l < h) (h1 : h < 1) :
    ¬ witness t l i u := by
  rintro ⟨w,a,b,c,d,lo,hi,x,strict⟩
  have e := residual_dot ht hh hu hv hz w l a b
  have f := residual_dot ht hh hu hv hz w 1 c d
  have p : 0 ≤ v ⬝ᵥ residual t l a b i u w :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (vp j).le (lo j))
  have q : 0 ≤ v ⬝ᵥ residual t 1 c d i u w :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (vp j).le (hi j))
  rw [e] at p
  rw [f] at q
  have z : v ⬝ᵥ w = 0 := by
    rcases lt_trichotomy (v ⬝ᵥ w) 0 with a|a|a
    · exact False.elim ((mul_neg_of_pos_of_neg (sub_pos.mpr hl) a).not_ge p)
    · exact a
    · exact False.elim ((mul_neg_of_neg_of_pos (sub_neg.mpr h1) a).not_ge q)
  rw [z,mul_zero] at e f
  exact strict.elim (at_zero vp lo e x) (at_zero vp hi f x)

end
end Theory.KitaevCut.BondBalance
