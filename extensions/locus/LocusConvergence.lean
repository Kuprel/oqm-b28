import LocusEnergy
import LocusNear

/-!
# Two-sided approximation of the zero set by finite rows
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem eventually_near (he : 0 < e) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ x ∈ zeroSet, ∃ y ∈ row n, |x-y| < e := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/e^2)
  refine ⟨k+1,fun n hn x hx => ?_⟩
  have hi : (k:ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  obtain ⟨y,hy,hw⟩ := nearby (by omega : 0 < n) hx
  refine ⟨y,hy,?_⟩
  by_contra! hd
  have hs := pow_le_pow_left₀ he.le hd 2
  rw [sq_abs] at hs
  have ht := (div_lt_iff₀ (by positivity)).mp (hk.trans_le hi)
  exact hw.not_ge (ht.le.trans (mul_le_mul_of_nonneg_left hs (by positivity)))

theorem exclude {K : Set ℝ} (hc : IsCompact K) (hu : K ⊆ Icc (0:ℝ) 1)
    (hs : ∀ x ∈ K, x ∉ zeroSet) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ x ∈ row n, x ∉ K := by
  by_cases hK : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hK (density_cont.mono hu)
    have hh : 0 < densityE (physical x) :=
      lt_of_le_of_ne (density_nonneg (physical_mem (hu hx)))
        (fun he => hs x hx ⟨hu hx,he.symm⟩)
    obtain ⟨k,hk⟩ := exists_nat_gt (49/(2*densityE (physical x)))
    refine ⟨k+1,fun n hn y hy hy' => ?_⟩
    have h₁ : (k:ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    have h₂ : densityE (physical x) ≤ densityE (physical y) := hm hy'
    have h₃ := (div_lt_iff₀ (by positivity)).mp (hk.trans_le h₁)
    have h₄ := density_bound (by omega : 0 < n) hy
    nlinarith only [h₂,hh,h₃,h₄,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨0,fun _ _ y _ hy => hK ⟨y,hy⟩⟩

theorem eventually_close (he : 0 < e) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ x ∈ row n, ∃ y ∈ zeroSet, |x-y| < e := by
  let U := ⋃ y ∈ zeroSet, Metric.ball y e
  have ho : IsOpen U := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
  have hu : zeroSet ⊆ U := fun x hx => mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self he⟩
  obtain ⟨k,hk⟩ := exclude (isCompact_Icc.diff ho) sdiff_subset
    (fun x hx hz => hx.2 (hu hz))
  refine ⟨k+1,fun n hn x hx => ?_⟩
  have hx₁ := Ico_subset_Icc_self (row_mem (by omega : 0 < n) hx)
  have hx₂ : x ∈ U := by
    by_contra h
    exact hk n (by omega) x hx ⟨hx₁,h⟩
  obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp hx₂
  exact ⟨y,hy,by simpa only [Metric.mem_ball,Real.dist_eq] using h⟩

theorem convergence (he : 0 < e) :
    ∃ k : ℕ, ∀ n ≥ k, (∀ x ∈ zeroSet, ∃ y ∈ row n, |x-y| < e) ∧
      (∀ x ∈ row n, ∃ y ∈ zeroSet, |x-y| < e) := by
  obtain ⟨k,hk⟩ := eventually_near he
  obtain ⟨l,hl⟩ := eventually_close he
  exact ⟨max k l,fun n hn => ⟨hk n (le_max_left _ _ |>.trans hn),
    hl n (le_max_right _ _ |>.trans hn)⟩⟩

end
end Theory.KitaevCut.Locus
