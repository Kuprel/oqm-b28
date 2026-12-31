import PascalCompare

/-!
# Exponential suppression of counts beyond the cutoff
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def cutoff (k : ℕ) := 2*k/23

theorem cutoff_le (k : ℕ) : cutoff k ≤ k := by unfold cutoff;omega

theorem strict_peak (hr : 0 < r) (hu : r < 2/25) :
    let a := r / (2/25)
    let b := (1-r)/(1-2/25)
    b^23 * a^2 < 1 := by
  intro a b
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;apply div_pos <;> linarith
  have hl : a < 1 := by unfold a;linarith
  have he : 23*b + 2*a = 25 := by unfold a b;ring
  apply (Real.log_neg_iff (by positivity : 0 < b^23*a^2)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Real.log_lt_sub_one_of_pos ha hl.ne,Real.log_le_sub_one_of_pos hb,he]

theorem choose_base (hq : 0 < q) (hl : q < 1) :
    ∃ z ∈ Ioo (0:ℝ) 1, q ≤ z^23 := by
  refine ⟨1+(q-1)/23,⟨by linarith,by linarith⟩,?_⟩
  apply le_trans _ (one_add_mul_le_pow (a := (q-1)/23) (by linarith) 23)
  norm_num
  linarith

theorem base_bound (hr : 0 < r) (hu : r < 2/25) :
    ∃ z ∈ Ioo (0:ℝ) 1, ∀ k j : ℕ, cutoff k < j →
      (1-r)^k*r^j ≤ z^k * ((1-2/25)^k*(2/25)^j) := by
  let a := r / (2/25)
  let b := (1-r)/(1-2/25)
  let q := b^23*a^2
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;apply div_pos <;> linarith
  have hl : a < 1 := by unfold a;linarith
  have hq : 0 < q := by unfold q;positivity
  have h₁ : q < 1 := strict_peak hr hu
  obtain ⟨z,hz,he⟩ := choose_base hq h₁
  refine ⟨z,hz,?_⟩
  intro k j hj
  have hm : 2*k ≤ j*23 := by unfold cutoff at hj;omega
  have hz' := hz.1
  have hh : b^k*a^j ≤ z^k := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 23 ≠ 0)).mp
    rw [mul_pow,← pow_mul a,pow_right_comm z k 23,pow_right_comm b k 23]
    refine le_trans ?_ (pow_le_pow_left₀ hq.le he k)
    rw [show q = b^23*a^2 from rfl,mul_pow,← pow_mul a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le hl.le hm) (by positivity)
  unfold b a at hh
  rw [div_pow,div_pow,div_mul_div_comm,div_le_iff₀ (mul_pos (pow_pos (by norm_num) k) (pow_pos (by norm_num) j))] at hh
  exact hh

end
end Theory.KitaevPauli.Ring.Pascal
