import SaddleSurplus

/-!
# The signed local limit on a shrinking arc
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

theorem real_value (n k : ℕ) (d t : ℝ) :
    centeredVal n k d t 0 =
      ((-(2 * ((lead n t (signed n t))⁻¹ ^ k)^2 * Drift.signal n k d t) / 2:ℝ):ℂ) := by
  rw [centeredVal,zero_turn,one_pow,one_mul,signedVal,val_real,val_real,val_real,
    Drift.signal,growth,mul_comm 2 k,pow_mul]
  push_cast
  ring

theorem real_limit (ht : 0 < t) (hu : Good (D t n) u (signed n t)) (d : ℝ) :
    Tendsto (fun k => centeredVal n k d t 0) atTop (𝓝 (amplitude u d:ℂ)) := by
  have hh := (Drift.signal_limit ht hu d).neg.div_const 2
  have he : -((u ⬝ᵥ (direction n *ᵥ u) - 1 + 2*d*odds u) * record (project u)^2) / 2 =
      amplitude u d := by unfold amplitude;ring
  rw [he] at hh
  simp_rw [real_value]
  exact (Complex.continuous_ofReal.tendsto _).comp hh

theorem signed_limit (hn : 0 < n) (ht : 0 < t)
    (hu : Good (D t n) u (signed n t)) (d y : ℝ) :
    Tendsto (fun k => centeredVal n k d t (angle y k)) atTop
      (𝓝 ((gauss n t y:ℂ)^2 * (amplitude u d:ℂ))) := by
  have hh := (compare_val hn ht y d).add ((real_limit ht hu d).const_mul ((gauss n t y:ℂ)^2))
  simpa only [zero_add,sub_add_cancel] using hh

theorem positive_limit (hn : 0 < n) (ht : 0 < t)
    (he : ∀ᶠ k in atTop, d + 1 < excess n k t) :
    ∃ v : ℝ, 0 < v ∧ ∀ y : ℝ,
      Tendsto (fun k => centeredVal n k d t (angle y k)) atTop
        (𝓝 (((gauss n t y)^2 * v : ℝ):ℂ)) := by
  obtain ⟨u,hu⟩ := witness n ht
  refine ⟨amplitude u d,amplitude_pos hn ht hu he,fun y => ?_⟩
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using signed_limit hn ht hu d y

end
end Theory.KitaevCut.Saddle
