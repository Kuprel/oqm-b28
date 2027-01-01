import WeakBondBound

/-! The signed ground value is positive below the strength bound. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


theorem vacuum (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (idx : i < n)
    (hv : Good (link t h n i) v s) : t-1 ≤ s := by
  obtain ⟨_,g⟩ := lift ht hh idx
  have hp := hv.pos g.neg g.conn (vac n)
  obtain ⟨h1,h2⟩ := vac_row ht n
  have m : D t n (vac n) (vac n) * v (vac n) ≤ (D t n *ᵥ v) (vac n) := by
    change _ ≤ ∑ y, D t n (vac n) y * v y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (vac n))]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y hy =>
      mul_nonneg (h2 y (Finset.ne_of_mem_erase hy)) (hv.nonneg y))
  have w : 0 ≤ (skip n i *ᵥ v) (vac n) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (skip_vac n i y) (hv.nonneg y)
  have e := congrFun hv.eig (vac n)
  rw [link,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at e
  rw [h1] at m
  exact le_of_mul_le_mul_right
    (m.trans (e ▸ le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh.2) w))) hp

theorem positive (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (idx : i < n)
    (small : h^2 < 2*t^2) (hu : Good (link t h n i) u s) : 0 < s := by
  by_contra! hn
  have lt : s < 0 := hn.lt_of_ne (fun he => by
    subst s
    exact small.not_ge (needed ht idx hu))
  let F (x : ℝ) := link (t+x) h n i
  have c : Continuous F := by
    exact ((continuous_signed n).comp (show Continuous (fun x : ℝ => t+x) by fun_prop)).add
      continuous_const
  have k : ∃ v r, Good (F 1) v r ∧ r < 0 := by
    refine sign_path c ?_ ?_ ?_ ⟨u,s,by simpa [F] using hu,lt⟩
    · intro x hx
      obtain ⟨_,g⟩ := lift (add_pos_of_pos_of_nonneg ht hx.1) hh idx
      exact exists_good g.dsym g.neg g.conn
    · intro x hx a m b y ha hb
      obtain ⟨_,g⟩ := lift (add_pos_of_pos_of_nonneg ht hx.1) hh idx
      exact eig_unique g.dsym (ha.pos g.neg g.conn) hb.nonneg hb.ne ha.eig hb.eig
    · intro x hx v r hv hz
      subst r
      have b := needed (add_pos_of_pos_of_nonneg ht hx.1) idx hv
      nlinarith [hx.1]
  obtain ⟨v,r,hv,hr⟩ := k
  have low := vacuum (add_pos ht zero_lt_one) hh idx hv
  linarith

end
end Theory.KitaevCut.WeakBond
