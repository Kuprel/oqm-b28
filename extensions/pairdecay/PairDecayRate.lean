import PairDecayWedge

/-!
# A geometric bound for the undistinguished paths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {U V : Matrix ι ι ℂ} {u : ι → ℝ} {x y : ι → ℂ}
    {A B R M L δ f g : ℝ} {l : ℕ} {o : ι}

variable {v w : ℕ → ι → ℂ}

theorem powers (hv : ∀ k, v (k+1) = U *ᵥ v k) (k i : ℕ) :
    v (k+i) = U^i *ᵥ v k := by
  induction i with
  | zero => simp
  | succ i ih => rw [← Nat.add_assoc,hv,ih,pow_succ',mulVec_mulVec]

theorem bounded_v (h : Controls P U) (hp : P *ᵥ u = u)
    (hv : ∀ k, v (k+1) = U *ᵥ v k) (h0 : Dom u A (v 0)) (k : ℕ) : Dom u A (v k) := by
  simpa only [← powers hv,zero_add] using stable (control_pow h k) (fix_pow hp k) h0

theorem early (hr : 1/2 ≤ r) (hk : k ≤ l) (hA : 0 ≤ A) :
    A ≤ 2^l * A * r^k := by
  have he : 1 ≤ 2^l * r^k := calc
    (1:ℝ) ≤ (2*r)^k := one_le_pow₀ (by linarith)
    _ ≤ 2^l*r^k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
        (pow_nonneg (by linarith) k)
  linarith only [mul_le_mul_of_nonneg_left he hA]

theorem decay_v (h : Controls P U) (hp : P *ᵥ u = u)
    (hv : ∀ k, v (k+1) = U *ᵥ v k) (h0 : Dom u A (v 0)) (hA : 0 ≤ A)
    (hu : ∀ i, 0 < u i) (ho : ‖U o o‖ + δ ≤ P o o)
    (hδ : 0 ≤ δ) (hm : ∀ i, M * u i ≤ (P^l) i o * u o)
    (hr : 1/2 ≤ r) (he : 1-M*δ ≤ r^(l+1)) (k : ℕ) :
    Dom u (2^(l+1) * A * r^k) (v k) := by
  have hr' : 0 < r := by linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ l+1
    · exact dom_mono hu (bounded_v h hp hv h0 k) (early hr hk hA)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
    rw [Nat.add_comm (l+1) j,powers hv j (l+1),pow_add r j,← mul_assoc]
    have hw := ih j (by omega)
    exact dom_mono hu (lost h hp hw (by positivity) hu ho hδ hm)
      (mul_le_mul_of_nonneg_left he (by positivity))

omit [Fintype ι] [DecidableEq ι] in
theorem choose_rate (hM : 0 < M) (hδ : 0 < δ) (hB : 0 < B) (l : ℕ) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 ≤ g → g ≤ L →
      1/2 ≤ 1-c*g ∧ 1-c*g ≤ 1 ∧
      1-M*(δ*g) ≤ (1-c*g)^(l+1) ∧
      1-B^2 + B^2/2 ≤ (1-c*g)^(l+1) := by
  let c := min ((M*δ)/(l+1:ℕ)) (min ((B^2/2)/((l+1:ℕ)*L)) ((1/2)/L))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun g hg hg' => ?_⟩
  have h1 : c*(l+1:ℕ) ≤ M*δ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h2 : c*((l+1:ℕ)*L) ≤ B^2/2 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : c*L ≤ 1/2 :=
    (le_div_iff₀ hL).mp ((min_le_right _ _).trans (min_le_right _ _))
  have h4 := (mul_le_mul_of_nonneg_left hg' hc.le).trans h3
  have h5 := one_add_mul_le_pow (show -2 ≤ -(c*g) by linarith) (l+1)
  rw [← sub_eq_add_neg] at h5
  refine ⟨by linarith,sub_le_self _ (mul_nonneg hc.le hg),?_,?_⟩
  · linarith only [h5,mul_le_mul_of_nonneg_right h1 hg]
  linarith only [h5,h2,mul_le_mul_of_nonneg_left hg' (show 0 ≤ c*(l+1:ℕ) by positivity)]

end
end Theory.KitaevCut.PairDecay
