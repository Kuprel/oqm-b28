import WeakBondMinimum

/-! A necessary pair of positive eigenvectors at a weakened link. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


def pencil (t : ℝ) (n i : ℕ) : Mat n := skip n i * link t 0 n i

theorem eigenvalue (hv : Good (link t h n i) v 0) :
    pencil t n i *ᵥ v = h • v := by
  rw [pencil,split t h,← mulVec_mulVec,add_mulVec,hv.eig,zero_smul,zero_add,
    smul_mulVec,mulVec_smul,mulVec_mulVec,skip_square,one_mulVec]

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ (D t n).det = 0 ∧
    ∃ i, 0 < i ∧ 2*i < n ∧ ∃ h ∈ Ioo t 1, 2*t^2 ≤ h^2 ∧ ∃ u v,
    Good (D t n) u 0 ∧ Good (link t h n i) v 0 ∧
    (∀ x, 0 < u x) ∧ (∀ x, 0 < v x) ∧
    pencil t n i *ᵥ u = u ∧ pencil t n i *ᵥ v = h • v ∧
    u ⬝ᵥ (skip n i *ᵥ v) = 0 ∧ expectation u i < 0 ∧
    (∀ j < n, expectation u i ≤ expectation u j) ∧
    2 * (BondMoment.slope u 0 + expectation u 0) + ((n:ℝ)-2) * expectation u i ≤ 0

theorem double (hn : 2 ≤ n) (ht : 0 < t) (hx : t ∈ Ioo (firstRoot n) (lastRoot n))
    (hu : Good (D t n) u 0) (hz : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) : obstruction n := by
  obtain ⟨i,hi,hj,neg,hmin,hb⟩ := minimum hn ht hu hz
  have h1 : t < 1 := hx.2.trans_le
    (root_bounds (lastRoot_greatest n).1.1 (lastRoot_greatest n).1.2).2
  have idx : i < n := by omega
  obtain ⟨h,hh,hr,v,hv,he⟩ := another ht h1 idx hu neg
  obtain ⟨_,g⟩ := lift ht (show h ∈ Ioc (0:ℝ) 1 from ⟨ht.trans hh.1,hh.2.le⟩) idx
  have d : (D t n).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,hu.ne,by rw [hu.eig,zero_smul]⟩
  have e : Good (link t 1 n i) u 0 := by rw [full]; exact hu
  refine ⟨t,hx,ht,d,i,hi,hj,h,hh,hr,u,v,hu,hv,
    hu.pos (site ht n).neg (site ht n).conn,hv.pos g.neg g.conn,?_,
    eigenvalue hv,he,neg,hmin,hb⟩
  rw [eigenvalue e,one_smul]

def test (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t → (D t n).det = 0 →
    ∀ i : ℕ, 0 < i → 2*i < n → ∀ h ∈ Ioo t 1, 2*t^2 ≤ h^2 →
      (link t h n i).det ≠ 0

theorem excluded (g : test n) : ¬ obstruction n := by
  rintro ⟨t,hx,ht,d,i,hi,hn,h,hh,hr,u,v,_,hv,_⟩
  exact g t hx ht d i hi hn h hh hr
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv.ne,by rw [hv.eig,zero_smul]⟩)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 2] with n hn hn'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  exact double hn' (h.falls j).pos (h.inside j) hu hl

theorem single (h : ∃ᶠ n in atTop, test n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.WeakBond
