import HitRenew

/-!
# The exact first-return threshold, including its boundary
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem first_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b)
    (h : b * root α n ≤ 1) (k : ℕ) : f α b n k ≤ b * root α n := by
  obtain ⟨v,hv,he⟩ := step_eigen ha n
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n+3) => v (point i)) Finset.univ_nonempty
  have h0 := hv (point i)
  have hq := mul_nonneg hb (root_nonneg ha n)
  have H (m : ℕ) : v (point i) • first α b n m ≤ (b * root α n) • v := by
    induction m with
    | zero =>
      rw [first,smul_zero]
      exact smul_nonneg hq (fun x => (hv x).le)
    | succ m ih =>
      have hh : v (point i) • (singles n + mask (first α b n m)) ≤ v := by
        intro x
        rcases single_cases x with ⟨j,rfl⟩|hx
        · simp only [Pi.smul_apply,Pi.add_apply,single_point,mask_point,add_zero,smul_eq_mul,mul_one]
          exact hi j (Finset.mem_univ _)
        have hl := (ih x).trans (mul_le_of_le_one_left (hv x).le h)
        simpa only [Pi.smul_apply,Pi.add_apply,mask,hx,zero_ne_one,ite_false,zero_add] using hl
      have hy := smul_le_smul_of_nonneg_left (step_order ha hh) hb
      rwa [step_smul,he,smul_comm b (v (point i)),smul_smul b (root α n)] at hy
  apply le_of_mul_le_mul_left _ h0
  rw [mul_comm _ (b * root α n),← first_point α b i]
  exact H k (point i)

theorem visits_of_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b)
    (hd : d < 1) (h : ∀ k, f α b n k ≤ d) : ∀ k, series α b n k ≤ 1/(1-d) := by
  have hp : 0 < 1-d := sub_pos.mpr hd
  intro k
  induction k with
  | zero => rw [series_zero];positivity
  | succ k ih =>
    have hl : 0 ≤ f α b n k := first_nn ha hb n k _
    have h₁ := mul_le_mul ih (h k) hl (one_div_pos.mpr hp).le
    refine (renewal_upper ha hb n k).trans ?_
    have eq : 1/(1-d)*(1-d) = 1 := div_mul_cancel₀ _ hp.ne'
    linarith only [eq,h₁]

theorem strict_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b) :
    b * root α n < 1 ↔ ∃ d < (1:ℝ), ∀ k : ℕ, f α b n k ≤ d := by
  constructor
  · intro h
    exact ⟨_,h,first_bound ha (zero_le_one.trans hb) h.le⟩
  rintro ⟨d,hd,h⟩
  exact visits_necessary ha hb (visits_of_bound ha (zero_le_one.trans hb) hd h)

theorem radius (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b) :
    b * root α n ≤ 1 ↔ ∀ k : ℕ, f α b n k ≤ 1 := by
  constructor
  · exact fun h k => (first_bound ha (zero_le_one.trans hb) h k).trans h
  intro h
  by_contra! hn
  have hp : 0 < root α n := (root_nonneg ha n).lt_of_ne (by
    intro he
    rw [← he,mul_zero] at hn
    norm_num at hn)
  obtain ⟨c,hc,hb'⟩ := exists_between ((div_lt_iff₀ hp).2 (by linarith : 1 < b * root α n))
  have hh : 1 ≤ c := le_trans ((le_div_iff₀ hp).2 (by simpa using root_le_one ha n)) hc.le
  have h₁ : 0 < b := by linarith
  have h₂ : c * root α n < 1 := by
    apply (strict_iff ha hh).2
    refine ⟨c/b,(div_lt_iff₀ h₁).2 (by linarith), fun k => ?_⟩
    rw [le_div_iff₀ h₁,mul_comm]
    exact (f_scale ha (zero_le_one.trans hh) hb'.le n k).trans
      (mul_le_of_le_one_right (zero_le_one.trans hh) (h k))
  exact h₂.not_ge ((div_lt_iff₀ hp).mp hc).le

end
end Theory.KitaevPauli.Ring.Hit
