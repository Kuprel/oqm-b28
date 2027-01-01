import FractionShared

/-!
# Failures at fixed rational fractions, with arbitrary large multiples
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Cluster
variable {x y w f : ℝ} {l : ℕ}

def Along (n N l i : ℕ) := ∀ᶠ j in atTop, Loss n (N*j) l (i*j)

theorem on_multiples (hN : 0 < N) (j : ℕ) :
    2*((N*j:ℕ):ℝ)*((i:ℝ)/((2*N:ℕ):ℝ)) = ((i*j:ℕ):ℝ) := by
  push_cast
  field_simp

theorem rational (hN : 0 < N) (h : Fails n l a b ((i:ℝ)/((2*N:ℕ):ℝ))) :
    Inside N i a b ∧ Along n N l i := by
  have hJ : Tendsto (fun j : ℕ => N*j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hN) tendsto_id
  have hj : ∀ᶠ j in atTop, Loss n (N*j) l (i*j) ∧ Inside (N*j) (i*j) a b := by
    filter_upwards [hJ.eventually h] with j he
    exact he (i*j) (by rw [on_multiples hN,sub_self,abs_zero]; norm_num)
  obtain ⟨j,⟨_,hh⟩,hj'⟩ := (hj.and (eventually_gt_atTop 0)).exists
  rw [inside_div (Nat.mul_pos hN hj'),← Nat.mul_assoc,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity : (j:ℝ) ≠ 0)] at hh
  exact ⟨(inside_div hN).mpr hh,hj.mono fun _ h' => h'.1⟩

theorem fixed_interval (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (l : ℕ) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ᶠ n in atTop, ∀ N i, Inside N i u v → Inside N i a b ∧ Along n N l i := by
  obtain ⟨u,v,hu,huv,hv,h⟩ := shared hs ha hb l
  refine ⟨u,v,hu,huv,hv,?_⟩
  filter_upwards [h] with n hn N i hi
  exact rational (inside_pos hi) (hn _ ((inside_div (inside_pos hi)).mp hi))

theorem uniform_block (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (l : ℕ) :
    ∃ B n₀ : ℕ, 0 < B ∧ ∀ᶠ N in atTop,
      ∃ s w : ℕ, N ≤ B*w ∧ ∀ i, s ≤ i → i < s+w →
        Inside N i a b ∧ ∀ n ≥ n₀, Along n N l i := by
  obtain ⟨u,v,hu,huv,_,h⟩ := fixed_interval hs ha hb l
  obtain ⟨B,hB,h'⟩ := subblock hu huv
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 h
  refine ⟨B,n₀,hB,?_⟩
  filter_upwards [h'] with N hN
  obtain ⟨s,w,hw,hi⟩ := hN
  exact ⟨s,w,hw,fun i h₁ h₂ => ⟨(hn n₀ le_rfl N i (hi i h₁ h₂)).1,
    fun n hn' => (hn n hn' N i (hi i h₁ h₂)).2⟩⟩

end
end Theory.KitaevCut.Fraction
