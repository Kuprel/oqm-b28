import InverseConeGrid

/-!
# A harmonic lower bound on the size of a violation
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {u v : Vec n}

def blockForm (m j k : ℕ) (u : Vec n) : ℝ :=
  ∑ i ∈ Finset.range k, form (point m j i) u / m

theorem form_term (hsize : 0 < nsq u)
    (he : (n+3:ℝ)*d*nsq (defect α β u) ≤ 5*nsq u)
    (hd : 0 < d) (hc : c < α) (hn : 20 < (n+3:ℝ)*d*(α-c)^2) :
    (β-α) * form β u < -c * nsq u := by
  by_contra! hf
  have r : (α-c) * nsq u ≤ α * nsq u + (β-α)*form β u := by
    linarith only [hf]
  have w := defect_lower (sub_nonneg.mpr hc.le) r
  have g := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (n+3:ℝ)*d)
  have t := mul_pos (show (0:ℝ) < 15 by norm_num) hsize
  linarith only [g,he,t,mul_lt_mul_of_pos_right hn hsize]

theorem harmonic_term (hm : 0 < m) (hc : 0 < c)
    (hβ : α < β) (hsize : 0 < nsq u)
    (hg : (β-α)*(m:ℝ) ≤ (i:ℝ)+1)
    (hf : (β-α)*form β u < -c * nsq u) :
    form β u / m < 1 / ((i:ℝ)+1) * (-c * nsq u) := by
  have ha : form β u < 0 := by
    have e := hf.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hsize)
    exact neg_of_mul_neg_right e (sub_nonneg.mpr hβ.le)
  have g := mul_le_mul_of_nonpos_right hg ha.le
  have s := mul_lt_mul_of_pos_right hf (show 0 < (m:ℝ) by positivity)
  rw [div_mul_eq_mul_div,one_mul]
  exact (div_lt_div_iff₀ (by positivity : 0 < (m:ℝ))
    (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith only [g,s])

theorem block_violation (h : Window p α (point m j 0) b d 0)
    (hc : 0 < c) (hcp : c < p) (hm : 0 < m) (hk : 0 < k)
    (hb : point m j (k-1) ≤ b) (hj : j = ⌊(m:ℝ)*α⌋₊) :
    ∃ l : ℕ, ∀ n ≥ l, ∃ u : Vec n, InCone u ∧ 0 < nsq u ∧
      blockForm m j k u < -c * harmonicSum k * nsq u := by
  have hα := hcp.trans_le h.left
  obtain ⟨l,hl⟩ := large_size (sub_pos.mpr hα) h.margin
  refine ⟨l,fun n hn => ?_⟩
  obtain ⟨u,hu,hsize,hq⟩ := ground_vector h.mem n
  obtain ⟨hl₁,hl₂⟩ := hl n hn
  refine ⟨u,hu,hsize,?_⟩
  rw [mul_comm (-c),mul_assoc,harmonicSum,Finset.sum_mul]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne')
  intro i hi
  have he : point m j i ∈ Icc (point m j 0) b :=
    ⟨point_mono hm j (Nat.zero_le _),(point_mono hm j
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))).trans hb⟩
  have hg := h.first.trans_le he.1
  have ht := form_term hsize (h.bound he hl₁ hq) h.margin hα hl₂
  exact harmonic_term hm hc hg hsize (by rw [hj]; exact grid_shift hm h.pos i) ht

end
end Theory.KitaevPauli.Ring.InverseCone
