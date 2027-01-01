import JunctionGapLift

/-! The product of the two positive ground vectors supplies the comparison plane. -/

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

def axis (x : V m) (y : V n) := tensor x (fun _ => 1) y

def rot (m n : ℕ) := box (1 : Mat m) (X*Z) (1 : Mat n)

theorem axis_positive (ht : 0 < t)
    (hx : Good (arm t m) x a) (hy : Good (other t n) y b) (j : Cube (n+1+m)) :
    0 < axis x y j := by
  obtain ⟨⟨l,r,s⟩,rfl⟩ := (pack n m).surjective j
  rw [axis,tensor_at,mul_one]
  exact mul_pos (arm_positive ht hx l) (hy.pos (other_site ht n).2.1 (other_site ht n).2.2 s)

theorem axis_pair (x : V m) (y : V n) :
    space x y = (1/2 : ℝ) • (project (axis x y) + project (rot m n *ᵥ axis x y)) := by
  rw [axis,rot,tensor_mul,one_mulVec,one_mulVec]
  ext i j
  obtain ⟨⟨l,r,s⟩,rfl⟩ := (pack n m).surjective i
  obtain ⟨⟨l',r',s'⟩,rfl⟩ := (pack n m).surjective j
  simp only [space,project,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    box_at,vecMulVec_apply,tensor_at]
  cases r <;> cases r' <;>
    norm_num [Matrix.one_apply,Matrix.mul_apply,mulVec,dotProduct,Fintype.sum_bool,X,Z] <;> ring

theorem separated_lower (ht : 0 < t) (hx : Good (arm t m) x a)
    (hy : Good (other t n) y b) : Lower t (a^2+b^2) (n+1+m) m := by
  have hs : (link t 0 (n+1+m) m)ᵀ = link t 0 (n+1+m) m := by
    rw [link,transpose_add,transpose_smul,(site ht _).dsym,skip_symm]
  have hz : (link t 0 (n+1+m) m * link t 0 (n+1+m) m) *ᵥ axis x y =
      (a^2+b^2) • axis x y := by
    rw [WeakArm.square,axis,add_mulVec,tensor_mul,tensor_mul,one_mulVec,one_mulVec,one_mulVec,
      hx.sq,hy.sq]
    ext j
    obtain ⟨⟨l,r,k⟩,rfl⟩ := (pack n m).surjective j
    simp only [Pi.add_apply,tensor_at,Pi.smul_apply,smul_eq_mul]
    ring
  intro r
  rw [← symm_dot hs,mulVec_mulVec]
  exact lower_of_eigen (by rw [transpose_mul,hs]) (WeakArm.negative ht m n)
    (axis_positive ht hx hy) hz r

theorem product_bound {u v : V (n+1+m)} (ht : 0 < t) (hc : 0 ≤ c)
    (hu : Good (D t (n+1+m)) u 0) (hv : Good (link t h (n+1+m) m) v 0)
    (hh : h ∈ Ioo (0:ℝ) 1) (hx : Good (arm t m) x a) (hy : Good (other t n) y b)
    (ex : excited (arm t m) x a c) (ey : excited (other t n) y b c) :
    (a^2+b^2)*(a^2+b^2+c) ≤ h^2 := by
  have w : 0 < axis x y ⬝ᵥ u := Finset.sum_pos
    (fun j _ => mul_pos (axis_positive ht hx hy j)
      (hu.pos (site ht _).neg (site ht _).conn j)) Finset.univ_nonempty
  have hr : Rotation t m (rot m n) := rotation_at m n t
  apply subspace hr hu hv hh (separated_lower ht hx hy) (by positivity) w
  intro z h0 h1
  apply lift_gap ht hc hx hy ex ey
  rw [axis_pair,smul_mulVec,add_mulVec,project_mul,project_mul,h0,h1,
    zero_smul,zero_smul,add_zero,smul_zero]

end
end Theory.KitaevCut.JunctionGap
