import ModalSupport

/-!
# An exponential upper bound with a uniform error for finite rings
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

theorem approx (n : ℕ) (hx : x ∈ Icc (0:ℝ) (1/12)) :
    |root ((1-x)/2) n - bulk x| ≤ (1/2:ℝ) / ((n+3:ℕ):ℝ) := by
  have hp : (0:ℝ) < ((n+3:ℕ):ℝ) := by positivity
  have h := abs_le.mp (Theory.KitaevBlock.Tilt.quarter n (inside hx))
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul]
  have he : (root ((1-x)/2) n - bulk x)*((n+3:ℕ):ℝ) =
      -2*(ringE ((1-x)/2) n - ((n+3:ℕ):ℝ)*densityE ((1-x)/2)) := by
    unfold root bulk
    field_simp
    ring
  rw [he]
  exact abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩

theorem Contact.base (H : Contact a x g) (n : ℕ) : 1/2 ≤ root ((1-x)/2) n := by
  have hh := (abs_le.mp (approx n ⟨H.left.le.trans H.inner.1.le,H.inner.2.le⟩)).1
  have hb : (1/2:ℝ) / ((n+3:ℕ):ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith only [H.high,hh,hb]

theorem Contact.envelope (H : Contact a x g) (n : ℕ) (hy : y ∈ Icc a (1/12:ℝ)) :
    root ((1-y)/2) n ≤ root ((1-x)/2) n * exp (g*(y-x)+2/((n+3:ℕ):ℝ)) := by
  have h1 := (abs_le.mp (approx n ⟨H.left.le.trans hy.1,hy.2⟩)).2
  have h2 := (abs_le.mp (approx n ⟨H.left.le.trans H.inner.1.le,H.inner.2.le⟩)).1
  have hp : (0:ℝ) < ((n+3:ℕ):ℝ) := by positivity
  have hh : (0:ℝ) ≤ 1 / ((n+3:ℕ):ℝ) := by positivity
  rw [show (1/2:ℝ) / ((n+3:ℕ):ℝ) = (1/2:ℝ) * (1 / ((n+3:ℕ):ℝ)) by ring] at h1 h2
  have he : root ((1-y)/2) n ≤ bulk x * exp (g*(y-x)+1/((n+3:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith [H.high]))
    linarith only [H.tangent y hy,h1,mul_le_mul_of_nonneg_right H.high hh,hh]
  have hb : bulk x ≤ root ((1-x)/2) n * exp (1/((n+3:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith [H.base n]))
    linarith only [h2,mul_le_mul_of_nonneg_right (H.base n) hh]
  apply he.trans
  apply le_trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  rw [mul_assoc,← exp_add,show 1/((n+3:ℕ):ℝ) + (g*(y-x)+1/((n+3:ℕ):ℝ)) =
    g*(y-x)+2/((n+3:ℕ):ℝ) by ring]

end
end Theory.KitaevPauli.Ring.Modal
