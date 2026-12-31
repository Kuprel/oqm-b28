import TurnRoots

/-!
# A nonpositive direction at the root, without differentiating an eigenvector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

variable {u v : Cube n → ℝ}

theorem positive_overlap (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r n) v s) : 0 < u ⬝ᵥ v := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact mul_pos (hu.pos (site ht n).neg (site ht n).conn i)
    (hv.pos (site hr n).neg (site hr n).conn i)

theorem negative_pair (ht : 0 < t) (htr : t < r)
    (hu : Good (D t n) u 0) (hv : Good (D r n) v s) (hs : s < 0) :
    u ⬝ᵥ (direction n *ᵥ v) < 0 := by
  have e := pairing ht hu r v
  rw [hv.eig,dotProduct_smul,smul_eq_mul] at e
  have h := mul_neg_of_neg_of_pos hs (positive_overlap ht (ht.trans htr) hu hv)
  by_contra! hn
  linarith only [e,h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr.le) hn]

def shadow (n : ℕ) (t : ℝ) : Set (ℝ × (Cube n → ℝ)) :=
  zone (fun r => D r n) (-1) ∩
    ⋂ u ∈ {u | Good (D t n) u 0}, {p | u ⬝ᵥ (direction n *ᵥ p.2) ≤ 0}

theorem closed_shadow (n : ℕ) (t : ℝ) : IsClosed (Prod.fst '' shadow n t) := by
  have h : IsCompact (shadow n t) := by
    apply (zone_compact (continuous_signed n) (-1)).inter_right
    refine isClosed_biInter fun u _ => isClosed_le ?_ continuous_const
    have hc : Continuous (fun p : ℝ × (Cube n → ℝ) => direction n *ᵥ p.2) :=
      continuous_const.matrix_mulVec continuous_snd
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hc)
  exact (h.image continuous_fst).isClosed

theorem Falling.mem_shadow (h : Falling b n t) : Ioc t b ⊆ Prod.fst '' shadow n t := by
  intro r hr
  obtain ⟨v,s,hv,hs⟩ := h.right r hr
  have pos := h.pos.trans hr.1
  have low := ground_ge pos hv
  refine ⟨(r,v),⟨?_,?_⟩,rfl⟩
  · refine ⟨⟨pos.le,show r ≤ 1 by linarith⟩,?_,?_⟩
    · simpa only [hv.value] using hv
    · simpa only [hv.value,neg_one_mul,neg_nonneg] using hs.le
  · exact mem_iInter₂.mpr fun _ hu => (negative_pair h.pos hr.1 hu hv hs).le

theorem Falling.nonpositive (h : Falling b n t) :
    ∃ u, Good (D t n) u 0 ∧ u ⬝ᵥ (direction n *ᵥ u) ≤ 0 := by
  have hc := closure_minimal h.mem_shadow (closed_shadow n t)
  rw [closure_Ioc h.lt.ne] at hc
  obtain ⟨⟨r,v⟩,⟨hv,hp⟩,he⟩ := hc (show t ∈ Icc t b from ⟨le_rfl,h.lt.le⟩)
  change r = t at he
  subst r
  have hg : Good (D t n) v 0 := by
    have hh := hv.2.1
    exact (zero_of_singular h.singular hh) ▸ hh
  exact ⟨v,hg,mem_iInter₂.mp hp v hg⟩

end
end Theory.KitaevCut.Turn
