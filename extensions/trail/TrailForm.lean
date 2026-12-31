import TrailWeight

/-!
# Sharp quadratic bounds inside and outside the singleton set
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem arm (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b) (h : b*rate α n < 1)
    (hy : 1/b < y) {w : Vec n} (hw : mask w = w) (c d : ℝ)
    (he : c ≠ 0 → ∀ k, 1/b * f α b n (k+1) ≤ d) :
    (c • singles n + w) ⬝ᵥ Hit.step α (c • singles n + w) ≤
      d*c^2*((n+3:ℕ):ℝ) + y*(w ⬝ᵥ w) := by
  obtain ⟨k,hk,hh⟩ := potential ha hb h hy
  have hp := zero_lt_one.trans_le hb
  rw [← split_sum hw]
  apply comparison ha hk
  intro i hi
  rcases single_cases i with ⟨j,rfl⟩|hx
  · have hz := congrFun hw (point j)
    rw [mask_point] at hz
    simp only [Pi.add_apply,Pi.smul_apply,single_point,smul_eq_mul,← hz,mul_one,add_zero] at hi
    rw [step_point hp,test_point,single_point,ite_eq_left rfl,mul_one]
    exact he hi _
  rw [hx,ite_eq_right zero_ne_one]
  exact hh _ hx

theorem single_form (ha : α ∈ Ioo (0:ℝ) (1/2)) {w : Vec n} (hw : mask w = w) (c : ℝ) :
    (c • singles n + w) ⬝ᵥ Hit.step α (c • singles n + w) ≤
      (1-(1-2*α)^2)*c^2*((n+3:ℕ):ℝ) + w ⬝ᵥ w := by
  have ht : Tendsto (fun y : ℝ => (1-(1-2*α)^2)*c^2*((n+3:ℕ):ℝ) + y*(w ⬝ᵥ w))
      (𝓝[>] 1) (𝓝 ((1-(1-2*α)^2)*c^2*((n+3:ℕ):ℝ) + w ⬝ᵥ w)) := by
    have hh : Tendsto (fun y : ℝ => y) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hh.mul_const (w ⬝ᵥ w)).const_add ((1-(1-2*α)^2)*c^2*((n+3:ℕ):ℝ))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hr := (rate_order ha n).2
  exact arm ha le_rfl (by simpa only [one_mul] using hr.1.trans_lt hr.2)
    (by simpa using (show 1<y from hy)) hw c _ (fun _ k => by simpa using total_le ha n (k+1))

theorem inside_form (ha : α ∈ Ioo (0:ℝ) (1/2)) {w : Vec n} (hw : mask w = w) :
    w ⬝ᵥ Hit.step α w ≤ rate α n * (w ⬝ᵥ w) := by
  have hr := rate_order ha n
  have ht : Tendsto (fun y : ℝ => y) (𝓝[>] rate α n) (𝓝 (rate α n)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ht.mul_const (w ⬝ᵥ w))
  filter_upwards [Ioo_mem_nhdsGT (hr.2.1.trans_lt hr.2.2)] with y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy.1
  have hp := hr.1.trans_lt hz
  have hb : 1 ≤ 1/z := (one_le_div hp).mpr (hz'.trans hy.2).le
  have hh : 1/z * rate α n < 1 := by
    rw [div_mul_eq_mul_div,one_mul,div_lt_one hp]
    exact hz
  have h0 : 1/(1/z) < y := by simpa using hz'
  simpa using arm ha hb hh h0 hw 0 0 (by simp)

end
end Theory.KitaevPauli.Ring.Trail
