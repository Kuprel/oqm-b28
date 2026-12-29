import LiftFinite
import LiftNodes
import LiftTables

/-! Extend the interval of zero density with the all-length estimate. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Matrix Set KitaevLimit

variable {e α p : ℝ}

theorem square (lo : 353/5000 ≤ e) (hi : e ≤ 3553/50000) (n : ℕ) (v : Cube n → ℝ) :
    1/16384 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

theorem zero (lo : 50000/103553 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  rcases le_total (5000/10353) α with h | h
  · exact Depth.zero h hi
  have pos : 0 < α := by linarith
  have el : 353/5000 ≤ (1-2*α)/α := (le_div_iff₀ pos).mpr (by linarith)
  have eu : (1-2*α)/α ≤ 3553/50000 := (div_le_iff₀ pos).mpr (by linarith)
  apply density_zero_cubic (by linarith) (by linarith) (κ := 1/16384) _ (square el eu)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (1-2*α)/α) eu 3
  linarith

theorem limit_lower : 3553/50000 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have lo : 353/5000 ≤ z := (Depth.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square lo hz.2 n) root
  norm_num at h

/-- Up to 4960 sites the hard right end gives an additional exclusion. -/
noncomputable def finiteFloor (n : ℕ) : ℝ :=
  let k := max 6 n
  if k ≤ 4959 then
    9/125 + Real.sqrt ((247781/524288 + 7*(1643843699/17592186044416))/((k:ℝ)+1) -
      1643843699/17592186044416)
  else 0

theorem finiteFloor_le (n : ℕ) : finiteFloor n ≤ firstRoot n := by
  unfold finiteFloor
  set k := max 6 n
  dsimp only
  split
  · rename_i h
    have hk : 6 ≤ k := le_max_left _ _
    have r := finite_first (n := k) (e := 367/5000) hk le_rfl le_rfl (by
      have bound : (k:ℝ) ≤ 4959 := by exact_mod_cast h
      linarith)
    obtain ⟨pos,root⟩ := (firstRoot_least k).1
    have f := finite_necessary hk pos root
    have s : (247781/524288 + 7*(1643843699/17592186044416))/((k:ℝ)+1) -
        1643843699/17592186044416 ≤ (firstRoot k-9/125)^2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith only [f]
    refine le_trans ?_ (firstRoot_strictAnti.antitone (show n ≤ k from le_max_right _ _))
    linarith only [Real.sqrt_le_iff.mpr ⟨show 0 ≤ firstRoot k-9/125 by linarith, s⟩]
  · exact (firstRoot_least n).1.1.le

noncomputable def cutoff (n : ℕ) : ℝ :=
  max (max (Depth.cutoff n) (finiteFloor n)) (3553/50000 + Real.sqrt (1/16384/((n:ℝ)+1)))

theorem root_window {n : ℕ} (he : 0 < e) (hr : (D e n).det = 0) :
    cutoff n ≤ e := by
  refine max_le (max_le (Depth.root_window he hr) ((finiteFloor_le n).trans
    ((firstRoot_least n).2 ⟨he,hr⟩))) ?_
  have h := root_distance (by norm_num : (0:ℝ) < 3553/50000) he
    (square (by norm_num) le_rfl n) hr
  have lo := (limit_lower.trans_lt (rootLimit_lt n)).trans_le ((firstRoot_least n).2 ⟨he,hr⟩)
  have s : 1/16384/((n:ℝ)+1) ≤ (e-3553/50000)^2 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h)
  linarith only [Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr lo.le, s⟩]

theorem after_zero (hp : 0.4601 < p) (zp : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) :
    densityE α < 554727180706609/1906898866361413218 := by
  rcases le_total α (50000/103553) with h | h
  · have bound := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) ⟨hx.1,h⟩ zp
      (zero le_rfl (by norm_num))
    have hs := Real.sqrt_nonneg (2 * densityE α)
    have ht : √(2 * densityE α) < 23552647/976447353 := by
      linarith only [bound, hp, mul_nonneg (sub_nonneg.mpr hp.le) hs]
    have he := density_nonneg (α := α) ⟨by linarith [hx.1], hx.2⟩
    have sq := pow_lt_pow_left₀ ht hs (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at sq
    linarith only [sq]
  rw [zero h hx.2]
  norm_num

end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.square
#audit_theorem Theory.KitaevCut.Count.Lift.zero
#audit_theorem Theory.KitaevCut.Count.Lift.limit_lower
#audit_theorem Theory.KitaevCut.Count.Lift.finiteFloor_le
#audit_theorem Theory.KitaevCut.Count.Lift.root_window
#audit_theorem Theory.KitaevCut.Count.Lift.after_zero
