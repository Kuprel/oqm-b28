import AnchorAngleLine

/-! A single quadratic inequality on every orientation suffices at unbounded lengths. -/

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

def loss (t : ℝ) (m n : ℕ) : Prop :=
  ∃ v, Good (D t (n+1+m)) v 0 ∧ ∃ z, moment m n v z < 0

theorem either_side (m n : ℕ) (ht : 0 < t) (u : V (n+1+m))
    (hu : Good (D t (n+1+m)) u 0) (h : expectation u m < 0) :
    loss t m n ∨ loss t n m := by
  have h0 := Theory.KitaevCut.Localization.kernel hu
  by_cases e : check m n u
  · right
    apply negative_moment n m ht _ (kernel m n u h0)
    exact fun e' => h.not_ge (bond m n u (hu.pos (site ht _).neg (site ht _).conn) e e')
  · exact Or.inl (negative_moment m n ht _ h0 e)

def obstruction (k : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot k) (lastRoot k), 0 < t ∧ (D t k).det = 0 ∧
    ∃ m n, k = n+1+m ∧ 0 < m ∧ 0 < n ∧ loss t m n

theorem derive {k : ℕ} (g : WeakBond.obstruction k) : obstruction k := by
  obtain ⟨t,hx,ht,det,i,hi,hn,h,hh,_,u,v,hu,hv,_,_,_,_,_,hk,hm,hb⟩ := g
  let n := k-1-i
  have eq : k = n+1+i := by dsimp [n]; omega
  have hp : 0 < n := by omega
  clear_value n
  subst k
  refine ⟨t,hx,ht,det,?_⟩
  rcases either_side i n ht u hu hk with e|e
  · exact ⟨i,n,rfl,hi,hp,e⟩
  · exact ⟨n,i,by omega,hp,hi,e⟩

def test (k : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot k) (lastRoot k), 0 < t → (D t k).det = 0 →
    ∀ m n : ℕ, k = n+1+m → 0 < m → 0 < n →
    ∀ u, Good (D t (n+1+m)) u 0 → ∀ z, 0 ≤ moment m n u z

theorem excluded {k : ℕ} (h : test k) : ¬ obstruction k := by
  rintro ⟨t,hx,ht,det,m,n,hk,hm,hn,v,hv,z,hz⟩
  exact hz.not_ge (h t hx ht det m n hk hm hn v hv z)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ k in atTop, obstruction k :=
  (WeakBond.necessary hp hfail).mono fun _ h => derive h

theorem single (h : ∃ᶠ k in atTop, test k) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.AnchorAngle
