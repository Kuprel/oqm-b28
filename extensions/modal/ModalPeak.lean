import ModalEnvelope

/-!
# The largest summand controls the walk mass
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

structure Peak (n j : ℕ) (x : ℝ) : Prop where
  mem : j ≤ steps n
  top : ∀ i ≤ steps n, scaled n i x ≤ scaled n j x

theorem exists_peak (n : ℕ) (x : ℝ) : ∃ j, Peak n j x := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range (steps n+1))
    (fun i => scaled n i x) ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),fun i hi =>
    hm i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

theorem valid (hx : x ∈ Ioc (0:ℝ) (1/12)) :
    (1-x)/2 ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem scaled_pos (hx : x ∈ Ioc (0:ℝ) (1/12)) (hj : j ≤ steps n) :
    0 < scaled n j x := by
  have hc := positive n hj
  have hh := hx.1
  have hl : 0 < 1-x := by linarith [hx.2]
  unfold scaled profile
  positivity

theorem Peak.bound (P : Peak n j x) (hx : x ∈ Ioc (0:ℝ) (1/12)) :
    root ((1-x)/2) n ^ steps n ≤ (4:ℝ)^(n+3) * scaled n j x := by
  refine (mass_bounds (valid hx) n (steps n)).1.trans ?_
  rw [mass_sum (valid hx).1]
  have hs : (∑ i ∈ Finset.range (steps n+1), term n i ((1-x)/2)) ≤
      ∑ _ ∈ Finset.range (steps n+1), scaled n j x := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← scaled_term]
    exact P.top i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast four_bound (n+3))
    (scaled_pos hx P.mem).le)

theorem Peak.compare (P : Peak n j x) (H : Contact a x g) (hy : y ∈ Icc a (1/12:ℝ)) :
    scaled n j y ≤ (2:ℝ)^(n+3) * ((4:ℝ)^(n+3) * scaled n j x *
      exp (g*(y-x)+2/((n+3:ℕ):ℝ))^steps n) := by
  have hx : x ∈ Ioc (0:ℝ) (1/12) := ⟨H.left.trans H.inner.1,H.inner.2.le⟩
  have hg := valid (show y ∈ Ioc (0:ℝ) (1/12) from ⟨H.left.trans_le hy.1,hy.2⟩)
  have ht := term_le_mass (Ioo_subset_Ioc_self hg) P.mem
  rw [← scaled_term] at ht
  refine (ht.trans (mass_bounds hg n _).2).trans (mul_le_mul_of_nonneg_left ?_
    (by positivity))
  apply le_trans (pow_le_pow_left₀ (root_nonneg hg n) (H.envelope n hy) _)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (P.bound hx) (by positivity)

end
end Theory.KitaevPauli.Ring.Modal
