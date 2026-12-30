import SusceptibilityClip

/-!
# A linear response criterion at the boundary
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem value_sq (ht : 0 < t) (n : ℕ) : value t n ^ 2 = total t (n+1) :=
  (total_eq ht (ground ht n)).symm

theorem small_value (ht : 0 < t) (hz : bulk t = 0) (n : ℕ) : value t n < 1 := by
  have a := total_bounded ht hz (n+1)
  rw [← value_sq ht] at a
  nlinarith only [a]

theorem loss_small (ht : 0 < t) (hz : bulk t = 0) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, loss t n < x := by
  obtain ⟨ha,hb⟩ := factor_range ht
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < x/2*t) hb
  have p : factor t ^ k / t < x/2 := (div_lt_iff₀ ht).mpr hk
  have hk' := level_pos ht k
  have g : 0 < 1+4*level t k := by positivity
  filter_upwards [saturated ht hz (by positivity : 0 < x/2/(1+4*level t k))] with n hn
  have lo := (deficit_bounds ht ht.le n).1
  have a := (lt_div_iff₀ g).mp (hn t ⟨ht.le,le_rfl⟩)
  have b := mul_le_of_le_one_left (by positivity : 0 ≤ factor t ^ k/t) (small_value ht hz n).le
  linarith only [loss_le ht n k,a,b,p,lo]

theorem loss_gap (ht : 0 < t) (hp : 0 < bulk t) :
    ∃ x : ℝ, 0 < x ∧ ∀ᶠ n : ℕ in atTop, x < loss t n := by
  obtain ⟨y,hy,he⟩ := uniform_gap ht hp
  refine ⟨y*t/(1+t),by positivity,?_⟩
  filter_upwards [he] with n hn
  apply (div_lt_iff₀ (by positivity : 0 < 1+t)).mpr
  rw [mul_comm (loss t n)]
  exact ((lt_div_iff₀ ht).mp (hn t ⟨ht,le_rfl⟩)).trans_le (loss_ge ht n)

theorem zero_iff_loss (ht : 0 < t) :
    bulk t = 0 ↔ Tendsto (loss t) atTop (𝓝 0) := by
  constructor
  · exact fun hz => tendsto_order.mpr
      ⟨fun _ hx => Eventually.of_forall fun n => hx.trans_le (loss_range ht n).1,
       fun _ hx => loss_small ht hz hx⟩
  · intro h
    by_contra hz
    obtain ⟨x,hx,he⟩ := loss_gap ht (lt_of_le_of_ne (nonnegative ht) (Ne.symm hz))
    obtain ⟨n,hn,h'⟩ := (he.and ((tendsto_order.mp h).2 _ hx)).exists
    exact hn.not_ge h'.le

end
end Theory.KitaevCut.Susceptibility
