import WeakArmSplit

/-! The bottom energy of the two separated arms is the sum of their bottom energies. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakArm
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}


theorem eigen (ht : 0 < t) (hx : Good (arm t m) x a) (hy : Good (arm t n) y b) :
    ∃ z : V (n+1+m), (∀ j, 0 < z j) ∧
      (link t 0 (n+1+m) m * link t 0 (n+1+m) m) *ᵥ z = (a^2+b^2) • z := by
  obtain ⟨v,hv,hp⟩ := twin ht hy
  let c : Bool → ℝ := fun _ => 1
  refine ⟨tensor x c v,?_,?_⟩
  · intro j
    obtain ⟨⟨p,k,r⟩,rfl⟩ := (pack n m).surjective j
    rw [tensor_at]
    exact mul_pos (mul_pos (arm_positive ht hx p) zero_lt_one) (hp r)
  · rw [square,add_mulVec,tensor_mul,tensor_mul,one_mulVec,one_mulVec,one_mulVec,
      hx.sq,hv.sq]
    ext j
    obtain ⟨⟨p,k,r⟩,rfl⟩ := (pack n m).surjective j
    simp only [Pi.add_apply,tensor_at,Pi.smul_apply,smul_eq_mul]
    ring

def Lower (t d : ℝ) (n i : ℕ) : Prop :=
  ∀ z : V n, d * (z ⬝ᵥ z) ≤ (link t 0 n i *ᵥ z) ⬝ᵥ (link t 0 n i *ᵥ z)

theorem arms (ht : 0 < t) (hx : Good (arm t m) x a) (hy : Good (arm t n) y b) :
    Lower t (a^2+b^2) (n+1+m) m := by
  obtain ⟨z,hp,hz⟩ := eigen ht hx hy
  have hs : (link t 0 (n+1+m) m)ᵀ = link t 0 (n+1+m) m := by
    rw [link,transpose_add,transpose_smul,(site ht _).dsym,skip_symm]
  intro r
  rw [← symm_dot hs,mulVec_mulVec]
  exact lower_of_eigen (by rw [transpose_mul,hs]) (negative ht m n) hp hz r

theorem lower (ht : 0 < t) (idx : i < n) {x : V i} {y : V (n-1-i)}
    (hx : Good (arm t i) x a) (hy : Good (arm t (n-1-i)) y b) :
    Lower t (a^2+b^2) n i := by
  have e := arms ht hx hy
  rw [show (n-1-i)+1+i = n by omega] at e
  exact e

end
end Theory.KitaevCut.WeakArm
