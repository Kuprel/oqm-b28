import FieldCost

/-! The boundary estimate in terms of functions on the bit strings. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Field
open Finset Matrix
noncomputable section

theorem skew_right {e : ℝ} (he : 0 < e) {n a : ℕ} (ha : a+1 < n) {K : Mat}
    (sk : Skew (2^(a+1)) K) (φ : ℕ → ℝ) :
    0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (n-a), hh (1+e) n (a+(k+1)) φ -
      ∑ x ∈ range (2^n), φ x * act (a+1) (jump (fun u => sgnb u a) K) φ (x ^^^ (1 <<< (a+1))) +
      ∑ x ∈ range (2^n), act (a+1) K φ x^2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a+1+m := ⟨n-(a+1), by omega⟩
  have hm : 1 < 2^m := one_lt_pow₀ (by decide) (by omega)
  have ex : ∀ f : ℕ → ℝ, ∃ v : Cube m → ℝ, ∀ y < 2^m, v (wd m y) = f y := by
    classical
    intro f
    refine ⟨fun c : Cube m => if h : ∃ x, x < 2^m ∧ wd m x = c then f h.choose else 0, fun x hx => ?_⟩
    have h : ∃ y, y < 2^m ∧ wd m y = wd m x := ⟨x,hx,rfl⟩
    simp only [dite_eq_left h]
    rw [wd_inj m _ _ h.choose_spec.1 hx h.choose_spec.2]
  choose v hv using fun u => ex fun y => φ (u+2^(a+1)*y)
  let s := fun u => sgnb u a
  have key := skew_gen (site he m) sk s v
  have f2 : ∀ u w, v u ⬝ᵥ (T m *ᵥ v w) =
      ∑ y ∈ range (2^m), φ (u+2^(a+1)*y) * φ (w+2^(a+1)*(y ^^^ 1)) := by
    intro u w
    rw [dot_wd]
    refine sum_congr rfl fun y hy => ?_
    rw [T_wd m _ (mem_range.1 hy), Nat.mod_eq_of_lt hm, hv u y (mem_range.1 hy),
      hv w _ (Nat.xor_lt_two_pow (mem_range.1 hy) hm)]
  have f3 : ∀ u < 2^(a+1), (∑ w ∈ range (2^(a+1)), K u w • v w) ⬝ᵥ (∑ w ∈ range (2^(a+1)), K u w • v w) =
      ∑ y ∈ range (2^m), act (a+1) K φ (u+2^(a+1)*y)^2 := by
    intro u hu
    rw [dot_wd]
    refine sum_congr rfl fun y hy => ?_
    have : (∑ w ∈ range (2^(a+1)), K u w • v w) (wd m y) = act (a+1) K φ (u+2^(a+1)*y) := by
      have sa : ∀ c : Cube m, (∑ w ∈ range (2^(a+1)), K u w • v w) c = ∑ w ∈ range (2^(a+1)), K u w * v w c := fun c => by
        rw [Finset.sum_apply]; rfl
      rw [act_apply K φ hu]
      exact (sa _).trans (sum_congr rfl fun w _ => congrArg _ (hv w y (mem_range.1 hy)))
    exact (congrArg₂ (· * ·) this this).trans (pow_two _).symm
  have f3' := sum_congr (s₁ := range (2^(a+1))) rfl fun u hu => f3 u (mem_range.1 hu)
  rw [f3', ← split_pow (a+1) m fun x => act (a+1) K φ x^2] at key
  have g1 : ∑ x ∈ range (2^(a+1+m)), φ x * act (a+1) (jump s K) φ (x ^^^ (1 <<< (a+1))) =
      ∑ u ∈ range (2^(a+1)), ∑ w ∈ range (2^(a+1)), jump s K u w * (v u ⬝ᵥ (T m *ᵥ v w)) := by
    rw [split_pow]
    refine sum_congr rfl fun u hu => ?_
    simp only [f2,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    have hu := mem_range.1 hu
    have h := xor_mid (v := 0) hu (mem_range.1 hy) hm
    simp only [mul_zero, add_zero] at h
    rw [h, act_apply _ φ hu, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  rw [g1, ← suffix_cost he _ _ _ _ hv]
  exact key

end
end Theory.KitaevCut.Window.Field
