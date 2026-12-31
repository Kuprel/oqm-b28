import ExcursionLimits

/-!
# A quotient of polynomial walks tends to the boundary derivative
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def numerator (t : ℝ) (n i : ℕ) :=
  2 * ((T (n+1) *ᵥ plain t n i) ⬝ᵥ marked t n i)

def denominator (t : ℝ) (n i : ℕ) :=
  plain t n i ⬝ᵥ plain t n i

def ratio (t : ℝ) (n i : ℕ) := numerator t n i / denominator t n i

theorem overlap (ht : 0 < t) (n i : ℕ) :
    u t n ⬝ᵥ plain t n i = peak t n ^ i * seed t n := by
  induction i with
  | zero => simp [seed,plain,Walk.blank]
  | succ i ih =>
    rw [plain.eq_2,symm_dot (upper_tr ht n), (upper_eigen _ _).mpr (ground ht n).sq,
      smul_dotProduct,smul_eq_mul,ih,pow_succ',mul_assoc]

theorem denominator_pos (ht : 0 < t) (n i : ℕ) : 0 < denominator t n i := by
  refine (dot_self_nonneg (plain t n i)).lt_of_ne fun h => ?_
  have he := overlap ht n i
  rw [dotProduct_self_eq_zero.mp h.symm,dotProduct_zero] at he
  exact (mul_pos (pow_pos (peak_pos ht _) i) (seed_pos ht n)).ne he

theorem ratio_eq (ht : 0 < t) (n i : ℕ) :
    ratio t n i =
    2 * ((T (n+1) *ᵥ scaled t n i) ⬝ᵥ crossing t n i) / (scaled t n i ⬝ᵥ scaled t n i) := by
  rw [ratio,numerator,denominator,scaled,crossing,mulVec_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  have h : 0 < factor t n i := inv_pos.mpr (pow_pos (peak_pos ht _) i)
  rw [mul_left_comm 2,mul_div_mul_left _ _ h.ne',mul_left_comm 2,mul_div_mul_left _ _ h.ne']

theorem ratio_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (ratio t n) atTop (𝓝 (susceptibility t n)) := by
  have hu := scaled_limit ht n
  have hd := dot_limit hu hu
  have hn := (tendsto_const_nhds (x := (2:ℝ))).mul
    (dot_limit (mulVec_limit (tendsto_const_nhds (x := T (n+1))) hu) (crossing_limit ht n))
  have hp := seed_pos ht n
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,(ground ht n).unit,
    mul_one] at hd
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← source] at hn
  have hl := hn.div hd (mul_pos hp hp).ne'
  rw [mul_left_comm 2,mul_div_mul_left _ _ hp.ne',mul_left_comm 2,mul_div_cancel_left₀ _ hp.ne'] at hl
  rw [susceptibility_eq,loss,sub_sub_cancel]
  exact hl.congr' (Eventually.of_forall fun i => (ratio_eq ht n i).symm)

theorem derivative_comparison (ha : 0 < a) (hab : a < b)
    (h : ∀ K : ℕ, ∃ i ≥ K, ratio b n i ≤ ratio a n i) :
    susceptibility b n ≤ susceptibility a n := by
  by_contra! h'
  obtain ⟨c,hc,hc'⟩ := exists_between h'
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (((tendsto_order.mp (ratio_limit ha n)).2 c hc).and
      ((tendsto_order.mp (ratio_limit (ha.trans hab) n)).1 c hc'))
  obtain ⟨i,hi,he⟩ := h K
  exact ((hK i hi).1.trans (hK i hi).2).not_ge he

end
end Theory.KitaevCut.Excursions
