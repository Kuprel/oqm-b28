import OddsIdentity

/-!
# Control of the inverse density error by the finite energy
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

def chosen (n : ℕ) (x : ℝ) := signed n (radiusAt n x)

theorem shift (hn : 0 < n) (hx : x ∈ target) (ht : radiusAt n x ≤ 1/4) :
    Turn.weight n * |radiusAt n x-reference x| ≤ |chosen n x|/4 + 1/Turn.weight n := by
  obtain ⟨hp,he⟩ := radius_at hn (interior hx)
  have hw := weight_pos n
  have h := error_estimate hp ht hx hw (ground_size hp ht n)
    (direction_bound (mode_good hp n).unit)
  rw [← identity hp hx he,abs_mul,abs_of_pos
    (show 0 < (2-x)*(2+radiusAt n x)*Turn.weight n ^ 2 from
      mul_pos (mul_pos (by linarith [(interior hx).2]) (by positivity)) (by positivity)),
    mul_assoc ((2-x)*(2+radiusAt n x))] at h
  have hh := (mul_le_mul_iff_right₀
    (show 0 < (2-x)*(2+radiusAt n x) by
      have h1 : 0 < 2-x := by linarith [(interior hx).2]
      positivity)).mp h
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [mul_add,mul_div_cancel₀ _ hw.ne']
  unfold chosen
  linarith only [hh]

theorem both_ways (hn : 0 < n) (hx : x ∈ target) (ht : radiusAt n x ≤ 1/4) :
    |chosen n x| ≤ |signed n (reference x)| + |chosen n x|/4 + 1/Turn.weight n ∧
    |signed n (reference x)| ≤ 5* |chosen n x|/4 + 1/Turn.weight n := by
  have ha := (radius_at hn (interior hx)).1
  have hb := ref_pos hx
  have h1 := compare ha hb n
  rw [abs_sub_comm] at h1
  have h2 := compare hb ha n
  have h3 := shift hn hx ht
  unfold chosen at *
  constructor <;> linarith only [h1,h2,h3]

end
end Theory.KitaevCut.Odds
