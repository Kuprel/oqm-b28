import OddsParameter

/-!
# Uniform signs outside the limiting interval
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def inspected (k i : ℕ) := 9*k ≤ 100*i ∧ 25*i ≤ 4*k

theorem inspected_iff (hk : 0 < k) : inspected k i ↔ share k i ∈ target := by
  have hp : 0 < (k:ℝ) := by positivity
  rw [inspected,share,target,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  have h1 : 9*k ≤ 100*i ↔ (9:ℝ)*k ≤ 100*i := by exact_mod_cast Iff.rfl
  have h2 : 25*i ≤ 4*k ↔ (25:ℝ)*i ≤ 4*k := by exact_mod_cast Iff.rfl
  rw [h1,h2]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h']

def Outside (a b : ℝ) (n k : ℕ) :=
  ∀ i, inspected k i →
    (share k i ≤ a → initial n k i < nextHome n k i) ∧
    (b ≤ share k i → nextHome n k i < initial n k i)

theorem fixed_outside (hn : 0 < n)
    (ha : a < point n (firstRoot n)) (hb : point n (lastRoot n) < b) :
    ∀ᶠ k in atTop, Outside a b n k := by
  have hc : IsCompact target := isCompact_Icc
  have hl := compact (hc.inter_right (isClosed_Iic (a:=a)))
    (fun k i => initial n k i < nextHome n k i)
    (fun x hx _ _ => at_negative hn (interior hx.1) (left_sign hn (interior hx.1)
       (lt_of_le_of_lt (show x ≤ a from hx.2) ha)))
  have hr := compact (hc.inter_right (isClosed_Ici (a:=b)))
    (fun k i => nextHome n k i < initial n k i)
    (fun x hx _ _ => at_positive hn (interior hx.1) (right_sign hn (interior hx.1)
       (lt_of_lt_of_le hb (show b ≤ x from hx.2))))
  filter_upwards [hl,hr,eventually_gt_atTop 0] with k h1 h2 hk i hi
  have hh := (inspected_iff hk).mp hi
  exact ⟨fun h => h1 i ⟨hh,h⟩,fun h => h2 i ⟨hh,h⟩⟩

theorem outside (ha : a < Zoom.rate rootLimit) (hb : Zoom.rate lastLimit < b) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, Outside a b n k := by
  have h1 := positions.1
  have h2 := h1.trans_le rootLimit_le_lastLimit
  have hl := point_limit h1 firstRoot_tendsto tendsto_id
  have hr := point_limit h2 lastRoot_tendsto tendsto_id
  filter_upwards [eventually_gt_atTop 0,hl.eventually (Ioi_mem_nhds ha),
    hr.eventually (Iio_mem_nhds hb)] with n hn hl' hr'
  exact fixed_outside hn hl' hr'

end
end Theory.KitaevCut.Odds
