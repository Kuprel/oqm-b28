import MovingLocal

/-!
# The excess conditioned on a moving total number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

variable {I : ℕ → ℕ} {u : Vec n}

def count (n k i : ℕ) := (bothStarts n k).coeff i

def gap (n k i : ℕ) :=
  ((chosenEmpty n k).coeff i:ℝ) - (chosenSingle n k).coeff i

def bias (n k i : ℕ) := gap n k i / (count n k i:ℝ)

def factorOf (n k i : ℕ) (t : ℝ) :=
  √(k:ℝ) * (growth n t)⁻¹^(2*k) * t^i * (2*π)

theorem factor_pos (ht : 0 < t) (hk : 0 < k) (n i : ℕ) :
    0 < factorOf n k i t := by
  have hg := growth_pos ht n
  unfold factorOf
  positivity

theorem scale_eq (n k i : ℕ) (d t : ℝ) :
    √(k:ℝ)*Band.coefficient n k i d t =
      factorOf n k i t * (gap n k i - d*(count n k i:ℝ)) := by
  unfold Band.coefficient Band.net factorOf gap count
  ring

theorem conditioning (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hI : ∀ᶠ k in atTop, |Band.offset n (T k) (L k) (I k)| ≤ 1)
    (hu : Good (D t n) u (signed n t)) :
    (∀ᶠ k in atTop, 0 < count n (L k) (I k)) ∧
    Tendsto (fun k => bias n (L k) (I k)) atTop (𝓝 (response u)) := by
  obtain ⟨z,hz,h⟩ := all_limits hn ht hT hL hI hu
  have hn₀ := h 0
  have hd := hn₀.sub (h 1)
  rw [sub_zero] at hn₀
  rw [show (response u-0)*z - (response u-1)*z = z by ring] at hd
  have hs : Tendsto (fun k => factorOf n (L k) (I k) (T k) * (count n (L k) (I k):ℝ))
      atTop (𝓝 z) := by
    refine hd.congr' (Eventually.of_forall fun k => ?_)
    rw [scale_eq,scale_eq]
    ring
  have hp : ∀ᶠ k in atTop, 0 < factorOf n (L k) (I k) (T k) := by
    filter_upwards [hT.eventually (Ioi_mem_nhds ht),hL.eventually (eventually_gt_atTop 0)]
      with k hk hl
    exact factor_pos hk hl _ _
  constructor
  · filter_upwards [hp,hs.eventually (Ioi_mem_nhds hz)] with k hk hk'
    have he : 0 < (count n (L k) (I k):ℝ) := pos_of_mul_pos_right hk' hk.le
    exact_mod_cast he
  have he := hn₀.div hs hz.ne'
  rw [mul_div_cancel_right₀ _ hz.ne'] at he
  refine he.congr' ?_
  filter_upwards [hp] with k hk
  rw [Pi.div_apply,scale_eq,zero_mul,sub_zero,mul_div_mul_left _ _ hk.ne']
  rfl

end
end Theory.KitaevCut.Moving
