import JunctionGapExcited

/-! Add the arm inequalities, accounting for the two-dimensional product space. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.JunctionGap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

theorem boxes {A : Mat m} {B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (box A 1 B).PosSemidef :=
  (ha.kronecker ((PosSemidef.one (n := Bool)).kronecker hb)).submatrix (pack n m).symm

def space (x : V m) (y : V n) := box (project x) 1 (project y)

theorem lift_eq (t a b c : ℝ) (x : V m) (y : V n) :
    let A := link t 0 (n+1+m) m
    A*A - (a^2+b^2+c) • (1 : Mat (n+1+m)) + c • space x y =
    box (residual (arm t m) x a c) 1 (1 : Mat n) +
    box (1 : Mat m) 1 (residual (other t n) y b c) +
    c • box (1 - project x) 1 (1 - project y) := by
  dsimp only
  rw [WeakArm.square]
  ext i j
  obtain ⟨⟨l,r,s⟩,rfl⟩ := (pack n m).surjective i
  obtain ⟨⟨l',r',s'⟩,rfl⟩ := (pack n m).surjective j
  simp only [residual,space,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,box_at,one_at]
  ring

theorem lift_gap (ht : 0 < t) (hc : 0 ≤ c)
    (hx : Good (arm t m) x a) (hy : Good (other t n) y b)
    (ex : excited (arm t m) x a c) (ey : excited (other t n) y b c)
    (z : V (n+1+m)) (hz : space x y *ᵥ z = 0) :
    (a^2+b^2+c) * (z ⬝ᵥ z) ≤ q (link t 0 (n+1+m) m) z := by
  obtain ⟨_,hs⟩ := has_site ht m
  have ps := ((boxes (residual_psd hs.dsym hx ex) (PosSemidef.one (n := Cube n))).add
    (boxes (PosSemidef.one (n := Cube m)) (residual_psd (other_site ht n).1 hy ey))).add
    ((boxes (project_bound hx.unit) (project_bound hy.unit)).smul hc)
  have eq := lift_eq t a b c x y
  dsimp only at eq
  rw [← eq] at ps
  have h := ps.dotProduct_mulVec_nonneg z
  have sym : (link t 0 (n+1+m) m)ᵀ = link t 0 (n+1+m) m := by
    rw [link,transpose_add,transpose_smul,(site ht _).dsym,skip_symm]
  rw [star_trivial,add_mulVec,smul_mulVec,hz,smul_zero,add_zero,sub_mulVec,
    smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,← q_eq sym] at h
  exact sub_nonneg.mp h

end
end Theory.KitaevCut.JunctionGap
