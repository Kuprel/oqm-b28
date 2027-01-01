import ModalLog

/-!
# Uniform localization of all maximizing indices at one limiting fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

def centerAt (g y : ℝ) : ℝ := 2*y+g*y*(1-y)

theorem Peak.control (P : Peak n j x) (H : Contact a x g) (hy : y ∈ Icc a (1/12:ℝ)) :
    (y-x)*((j:ℝ)-(steps n:ℝ)*centerAt g y) ≤ 5*((n+3:ℕ):ℝ) := by
  have hx : x ∈ Ioc (0:ℝ) (1/12) := ⟨H.left.trans H.inner.1,H.inner.2.le⟩
  have hh : y ∈ Ioc (0:ℝ) (1/12) := ⟨H.left.trans_le hy.1,hy.2⟩
  have hh' : 0 ≤ y*(1-y) := mul_nonneg hh.1.le (by linarith [hh.2])
  have hu := mul_le_mul_of_nonneg_right (P.log_upper H hy) hh'
  have hv := log_lower hx hh P.mem
  have ht : y*(1-y) ≤ 1 := by nlinarith [sq_nonneg (y-1/2)]
  unfold centerAt
  linarith only [hv,hu,mul_le_mul_of_nonneg_left ht (show 0 ≤ 5*((n+3:ℕ):ℝ) by positivity)]

theorem diff (hg : g ∈ Ioc (0:ℝ) (1/20)) (hx : 0 ≤ x) (h : x ≤ y) :
    centerAt g y - centerAt g x ≤ 3*(y-x) := by
  have h1 : g*(1-x-y) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1-x-y ≤ 1 by linarith) hg.1.le,hg.2]
  unfold centerAt
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]

theorem large (hc : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 5*((n+3:ℕ):ℝ) < d*(steps n:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (5/d)
  filter_upwards [eventually_ge_atTop m] with n hn
  have he : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  rw [steps,Nat.cast_pow,sq,← mul_assoc d]
  have hh := (div_lt_iff₀ hc).mp (hm.trans_le he)
  rw [mul_comm _ d] at hh
  exact mul_lt_mul_of_pos_right hh (by positivity)

theorem Contact.near (H : Contact a x g) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, Peak n j x →
      (j:ℝ) ∈ Ioo ((centerAt g x-δ)*steps n) ((centerAt g x+δ)*steps n) := by
  let h := min (δ/6) (min (x-a) (1/12-x))
  have hp : 0 < h := lt_min (by positivity)
    (lt_min (sub_pos.mpr H.inner.1) (sub_pos.mpr H.inner.2))
  have ht : h ≤ δ/6 := min_le_left _ _
  have hh : h ≤ min (x-a) (1/12-x) := min_le_right _ _
  have hm : x-h ∈ Icc a (1/12:ℝ) :=
    ⟨by linarith [(le_min_iff.mp hh).1],by linarith [H.inner.2]⟩
  have hl : x+h ∈ Icc a (1/12:ℝ) :=
    ⟨by linarith [H.inner.1],by linarith [(le_min_iff.mp hh).2]⟩
  have hu := diff H.rate (H.left.le.trans hm.1) (show x-h ≤ x by linarith)
  have hv := diff H.rate (H.left.le.trans H.inner.1.le) (show x ≤ x+h by linarith)
  filter_upwards [large (show 0 < h*δ/2 by positivity)] with n hn
  intro j P
  have he : 0 ≤ h*(steps n:ℝ) := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    have hw : centerAt g x - centerAt g (x-h) ≤ δ/2 := by linarith only [hu,ht]
    linarith only [P.control H hm,mul_le_mul_of_nonneg_left hw he,hn]
  · apply lt_of_mul_lt_mul_left _ hp.le
    have hw : centerAt g (x+h) - centerAt g x ≤ δ/2 := by linarith only [hv,ht]
    linarith only [P.control H hl,mul_le_mul_of_nonneg_left hw he,hn]

end
end Theory.KitaevPauli.Ring.Modal
