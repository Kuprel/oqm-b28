import ArrowFlux

/-!
# The long-walk limit and a decrease past any positive prefix
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem skew_vac (x : Vec n) : (skew n *ᵥ x) (vac n) = x (vac n) := by
  induction n with
  | zero => simp [skew,remove_zero]
  | succ n ih =>
    rw [skew_succ]
    have e := congrFun (fromBlocks_mulVec (skew n) 0 ((2:ℝ) • 1) (-skew n) x) (Sum.inl (vac n))
    exact e.trans (by simp only [Sum.elim_inl,zero_mulVec,add_zero]; exact ih (kept x))

theorem flow_zero (x : Vec n) (t : ℝ) : flow t 0 x = x (vac n) := by
  rw [flow,pow_zero,pow_zero,one_mulVec,one_mul,skew_vac]

theorem to_direction (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => flow t (2*k) u) atTop
      (𝓝 ((u ⬝ᵥ (direction n *ᵥ u)) * u (vac n))) := by
  have hc := radius_nonneg ht hu
  have h := tendsto_even (hu.pos (site ht n).neg (site ht n).conn)
    (stay_nonneg (layer_nonneg ht.le) hc) (stay_symm (layer_symm ht n) _)
    ((stay_iff hc).mpr (layer_mode ht hu)) (skew n *ᵥ u)
  rw [end_projection ht hu,skew_form] at h
  simpa only [flow,scale,stay,smul_pow,smul_mulVec,Pi.smul_apply,smul_eq_mul,walk] using
    tendsto_pi_nhds.mp h (vac n)

theorem decrease (ht : 0 < t) (hu : Good (D t n) u 0)
    (hσ : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) (hm : 0 < flow t m u) :
    ∃ k ≥ m, (D t n *ᵥ (walk n t ^ k *ᵥ (forward n *ᵥ u))) (vac n) < 0 := by
  have h := (to_direction ht hu).eventually (gt_mem_nhds
    ((mul_nonpos_of_nonpos_of_nonneg hσ (hu.nonneg _)).trans_lt hm))
  obtain ⟨j,hj,hd⟩ := ((eventually_ge_atTop m).and h).exists
  by_contra! hn
  have hle (i : ℕ) (hi : m ≤ i) : flow t m u ≤ flow t i u := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      apply ih.trans
      rw [← sub_nonneg,difference ht hu]
      have hx := hn i hi
      have hy := scale_pos ht n
      positivity
  exact (not_lt.mpr (hle (2*j) (by omega))) hd

theorem some_loss (ht : 0 < t) (hu : Good (D t n) u 0)
    (hσ : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ k, (D t n *ᵥ (walk n t ^ k *ᵥ (forward n *ᵥ u))) (vac n) < 0 := by
  have h : 0 < flow t 0 u := (flow_zero u t).symm ▸ hu.pos (site ht n).neg (site ht n).conn _
  obtain ⟨k,_,hk⟩ := decrease ht hu hσ h
  exact ⟨k,hk⟩

end
end Theory.KitaevCut.Arrow
