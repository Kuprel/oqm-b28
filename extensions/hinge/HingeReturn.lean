import HingeLimit

/-!
# A return forces two coefficients in the wrong order at every long length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem failure {u v : Vec n} (ht : 0 < t) (htr : t < r)
    (hu : Good (D t n) u s) (hs : 0 < s)
    (hv : Good (D r n) v a) (ha : a < 0) :
    ∀ᶠ k in atTop, Reversal n (2*k) := by
  filter_upwards [long_pos ht hu hs,long_neg (ht.trans htr) hv ha] with k hk hl
  by_contra h
  exact (pivot_of_clean h |>.sign ht htr hk).not_ge hl.le

theorem failure_after_root (ht : 0 < t) (htr : t < r) (hd : (D t n).det = 0)
    (hz : bulk r = 0) :
    ∀ᶠ k in atTop, Reversal (n+1) (2*k) := by
  obtain ⟨w,hw⟩ := root_witness ht hd
  have g := site ht (n+1)
  obtain ⟨u,s,hu⟩ := exists_good g.dsym g.neg g.conn
  have hs : 0 < s := signed_step (site ht n) ht hw hu
  obtain ⟨v,a,hv,ha⟩ := negative_of_zero (ht.trans htr) hz (n+1)
  exact failure ht htr hu hs hv ha

theorem excludes_zero (h : ∃ᶠ k in atTop, Once (n+1) (2*k)) (hr : firstRoot n < r) :
    0 < bulk r := by
  have hf := (firstRoot_least n).1
  have h0 := hf.1.trans hr
  have he : 1/(2+r) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  refine (density_nonneg he).eq_or_lt.resolve_left ?_
  intro hz
  obtain ⟨k,hk,hh⟩ := (h.and_eventually (failure_after_root hf.1 hr hf.2 hz.symm)).exists
  exact (once_iff _ _).mp hk hh

theorem forced (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, Reversal n (2*k) := by
  obtain ⟨N,z,hz⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr h)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N+1+j = N+j+1 by omega]
  have hf := hz.falls j
  have hr := hz.falls (j+1)
  obtain ⟨w,hw⟩ := root_witness hf.pos hf.singular
  have g := site hf.pos (N+j+1)
  obtain ⟨u,s,hu⟩ := exists_good g.dsym g.neg g.conn
  have hs : 0 < s := signed_step (site hf.pos _) hf.pos hw hu
  obtain ⟨v,a,hv,ha⟩ := hr.right _ ⟨hr.lt,le_rfl⟩
  exact failure hf.pos hf.lt hu hs hv ha

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, ∃ᶠ k in atTop, Once n (2*k)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨n,hn,ht⟩ := (h.and_eventually (forced hp he)).exists
  obtain ⟨k,hk,hh⟩ := (hn.and_eventually ht).exists
  exact (once_iff _ _).mp hk hh

end
end Theory.KitaevCut.Hinge
