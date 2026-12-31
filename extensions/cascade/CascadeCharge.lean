import CascadeDrop

/-!
# Charging a large fall to excess marks at the right endpoint
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

theorem short_drop (ha : 0 < a) (h : 0 ≤ b-a) (hl : ((n:ℝ)+1)*(b-a) ≤ 1)
    (hz : 9 ≤ z) (hs : signed n b ≤ 2) : height n z a - height n z b ≤ 0 := by
  obtain ⟨u,hu⟩ := witness n (ha.trans_le (sub_nonneg.mp h))
  have h1 := low_bound (ha.trans_le (sub_nonneg.mp h)) hu
  have h2 : |signed n b| ≤ 2 := abs_le.mpr ⟨by linarith,hs⟩
  have h3 : - (signed n b * (u ⬝ᵥ (direction n *ᵥ u))) ≤ 2*weight n := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul h2 (direction_bound hu.unit) (abs_nonneg _) (by norm_num)
  have hw : 1 ≤ weight n := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hw1 : (b-a)*weight n ≤ 1 := by
    rw [← weight_sq] at hl
    nlinarith only [hl,mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by norm_num : (2 : ℕ) ≠ 0)) h]
  have hd : b-a ≤ 1 := le_trans (le_mul_of_one_le_right h hw) hw1
  have he : (signed n a)^2 ≤ 9 := by
    linarith only [step_parabola ha h hl hu,hd,hw1,mul_le_mul_of_nonneg_left h3 h,
      (sq_le_sq₀ (abs_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)).mpr h2,sq_abs (signed n b)]
  apply log_move hz le_rfl
  rw [add_zero,one_mul]
  exact (he.trans hz).trans (le_max_left _ _)

def Ready (n k : ℕ) (t : ℝ) : Prop :=
  0 < put t (bothStarts n k) ∧ ∃ u : Vec n, Good (D t n) u (signed n t) ∧
    (1 - u ⬝ᵥ (direction n *ᵥ u)) / (2 * odds u) < excess n k t + 1

theorem ready (hn : 0 < n) (ht : 0 < t) : ∀ᶠ k in atTop, Ready n k t := by
  obtain ⟨u,hu⟩ := witness n ht
  let V := (1 - u ⬝ᵥ (direction n *ᵥ u)) / (2 * odds u)
  filter_upwards [eventually_positive hn ht hu,
    (excess_limit hn ht hu).eventually (Ioi_mem_nhds (show V-1 < V by linarith))] with k hk hw
  refine ⟨hk,u,hu,?_⟩
  change V-1 < excess n k t at hw
  change V < excess n k t + 1
  linarith

def rate (x d : ℝ) := 1 + 2*((16*(d+1)/x)/4)

theorem rate_nonneg (hx : 0 < x) (hd : 0 ≤ d) : 0 ≤ rate x d := by
  unfold rate
  positivity

theorem small_excess (hn : 0 < n) (hx : 0 < x) (hx' : x ≤ a)
    (h : 0 ≤ b-a) (hl : ((n:ℝ)+1)*(b-a) ≤ 1) (hd : 0 ≤ d)
    (hz : 9 ≤ z) (hk : Ready n k b) (he : excess n k b ≤ d) :
    height n z a - height n z b ≤ rate x d * (b-a) := by
  have ha := hx.trans_le hx'
  by_cases hs : signed n b ≤ 2
  · exact (short_drop ha h hl hz hs).trans (mul_nonneg (rate_nonneg hx hd) h)
  have hs' := le_of_not_ge hs
  obtain ⟨_,u,hu,hw⟩ := hk
  have hc := odds_positive hn (ha.trans_le (sub_nonneg.mp h)) hu
  rw [div_lt_iff₀ (by positivity : 0 < 2*odds u)] at hw
  refine ordinary_drop ha h hl hu hz (by positivity : 0 ≤ (16*(d+1)/x)/4)
    (by linarith) ?_
  by_contra! hg
  have ht := hx'.trans (sub_nonneg.mp h)
  have hf := loss hx ht (by positivity : 0 ≤ d+1) hu hs' hg
  linarith only [hf,hw,mul_le_mul_of_nonneg_right he hc.le]

end
end Theory.KitaevCut.Cascade
