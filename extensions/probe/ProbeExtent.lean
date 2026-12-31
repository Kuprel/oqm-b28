import ProbeLength

/-!
# The last passing sample recovers the first zero
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem zeroth (m : ℕ) : 0 ∈ good m := by
  refine in_good.mpr ⟨Nat.zero_le _,?_⟩
  rw [PassAt,mark,mul_zero]
  exact high_short (by simp) (by simp)

theorem good_nonempty (m : ℕ) : (good m).Nonempty := ⟨0,zeroth m⟩

def extent (m : ℕ) := (good m).max' (good_nonempty m)

theorem extent_good (m : ℕ) : extent m ∈ good m :=
  Finset.max'_mem _ (good_nonempty m)

theorem le_extent (hj : j ∈ good m) : j ≤ extent m := Finset.le_max' _ j hj

theorem extent_le (m : ℕ) : extent m ≤ m := (in_good.mp (extent_good m)).1

theorem extent_first (hm : 0 < m) :
    firstBound (sizeIndex m) < sample m (extent m) := by
  have ht := in_good.mp (extent_good m)
  have ha := sample_mem hm ht.1
  have hp := (passAt_iff hm ht.1).mp ht.2
  have hh := pass_le (in_accepted.mpr ⟨at_ceiling ha.1 (sizeIndex m),hp⟩)
  exact ((point_anti _).antitone (Nat.succ_le_succ hh)).trans_lt (cell ha.2 _).1

theorem extent_ceiling (hp : FirstZero p) (hl : 11/24 ≤ p) (hm : 0 < m) :
    sample m (extent m) - widthHalf m < p := by
  have ht : closest m p ∈ good m := in_good.mpr
    ⟨closest_le hl m,all_rows ⟨hl,hp.1.1.2⟩ hp.1.2 hm⟩
  have he := (sample_anti hm).antitone (le_extent ht)
  have hh := (bins_at_closest hp.1.1.2 hm).1
  linarith only [he,hh]

theorem size_tends : Tendsto sizeIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k+3)] with m hm
  have h := size_ge (show 0 < m by omega)
  omega

theorem extent_limit (hp : FirstZero p) (hl : 11/24 ≤ p) :
    Tendsto (fun m => ((extent m+1:ℕ):ℝ)/(24*(m:ℝ))) atTop (nhds (1/2-p)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have ht := (firstBound_limit hp hl).comp size_tends
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp ht _ (half_pos he)
  obtain ⟨l,hh⟩ := eventually_atTop.mp (tiny (show 0 < ε/4 by positivity))
  refine ⟨max (max k l) 1,fun m hm => ?_⟩
  have hm' : 0 < m := by omega
  have h0 := hk m (by omega)
  rw [Function.comp_apply,Real.dist_eq,abs_lt] at h0
  have h1 := hh m (by omega)
  have h2 := extent_first hm'
  have h3 := extent_ceiling hp hl hm'
  have h4 : ((extent m+1:ℕ):ℝ)/(24*(m:ℝ)) =
      1/2 - sample m (extent m) + 2*widthHalf m := by
    rw [sample,widthHalf,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [Real.dist_eq,h4,abs_lt]
  constructor <;> linarith only [h0.1,h1,h2,h3,halves_pos hm']

end
end Theory.KitaevPauli.Ring.Probe
