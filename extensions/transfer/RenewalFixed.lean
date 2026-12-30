import RenewalEnvelope

/-!
# Concatenation with a fixed series

A series with a bounded envelope at a larger radius has summable
layer norms at this radius. The same estimate applies after one
zero-run operation. We can multiply by these fixed factors on
either side of a varying argument.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Newton Finset
noncomputable section

variable {p s c : ℝ} {f g : Series} {F : Series → Series}

def Known (p : ℝ) (f : Series) := Summable (levelNorm p f)

theorem known_of_envelope (hp : 0 < p) (hs : p < s) (h : Within s c f) :
    Known p f := by
  have p0 : 0 < p := by linarith
  have s0 := p0.trans hs
  have ht : p/s < 1 := (div_lt_one s0).mpr hs
  apply Summable.of_nonneg_of_le (level_nonneg p0.le f) _
    ((summable_geometric_of_lt_one (by positivity) ht).mul_right c)
  intro n
  have hh := mul_le_mul_of_nonneg_left (h n) (show 0 ≤ (p/s)^n by positivity)
  apply le_trans _ hh
  unfold levelNorm
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem Control.known (h : Control s F) (hp : 1 < p) (hs : p < s) (hf : Weighted s f) :
    Known p (F f) := by
  obtain ⟨K,_,hh⟩ := h
  obtain ⟨c,hc⟩ := hf.bounded
  exact known_of_envelope (by linarith : 0 < p) hs (hh hc.nonneg hc.within)

theorem bit (p : ℝ) (i : Bool) : Known p (put i empty) := by
  have he : single 1 (put i empty) = put i empty := by
    funext w
    match w with
    | [] => simp [single,put]
    | [_] => simp [single]
    | _::_::_ => simp [single,put,empty]
  rw [← he]
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  simp only [mem_singleton] at hn
  simp [levelNorm,size_single,hn]

theorem concat_bound (hp : 0 ≤ p) (f g : Series) (n : ℕ) :
    levelNorm p (f ⋆ᵣ g) n ≤
      ∑ k ∈ range (n+1), levelNorm p f k * levelNorm p g (n-k) := by
  apply le_trans (mul_le_mul_of_nonneg_left (size_mul n f g) (pow_nonneg hp n))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  have hn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have ht : p^n = p^k * p^(n-k) := by rw [← pow_add,Nat.add_sub_of_le hn]
  unfold levelNorm
  rw [ht]
  exact le_of_eq (by ring)

theorem Control.left (h : Control p F) (hp : 0 ≤ p) (hf : Known p f) :
    Control p (fun u => f ⋆ᵣ F u) := by
  obtain ⟨K,hk,hl⟩ := h
  refine ⟨(∑' n, levelNorm p f n)*K,mul_nonneg (tsum_nonneg (level_nonneg hp f)) hk,?_⟩
  intro u c hc hu n
  apply le_trans (concat_bound hp f (F u) n)
  rw [mul_assoc]
  have hh : Summable (levelNorm p f) := hf
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (hh.sum_le_tsum (range (n+1)) (fun i _ => level_nonneg hp f i)) (mul_nonneg hk hc))
  rw [Finset.sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hl hc hu (n-k)) (level_nonneg hp f k)

theorem Control.right (h : Control p F) (hp : 0 ≤ p) (hf : Known p f) :
    Control p (fun u => F u ⋆ᵣ f) := by
  obtain ⟨K,hk,hl⟩ := h
  refine ⟨(∑' n, levelNorm p f n)*K,mul_nonneg (tsum_nonneg (level_nonneg hp f)) hk,?_⟩
  intro u c hc hu n
  apply le_trans (concat_bound hp (F u) f n)
  rw [mul_assoc]
  have hh : Summable (levelNorm p f) := hf
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (hh.sum_le_tsum (range (n+1)) (fun i _ => level_nonneg hp f i)) (mul_nonneg hk hc))
  rw [← Finset.sum_range_reflect (levelNorm p f),Finset.sum_mul]
  simp only [Nat.add_sub_cancel]
  apply sum_le_sum
  intro k _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hl hc hu k) (level_nonneg hp f _)

end
end Theory.KitaevCut.Renewal.Transfer
