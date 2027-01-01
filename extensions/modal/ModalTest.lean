import ModalSample

/-!
# A single prescribed coefficient comparison per rational point and ring
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

def passAt (n i b : ℕ) : Prop :=
  let j := sample n i b
  b*((j+1)*count n (steps n) (j+1)) ≤ (b+1)*((trials n-j)*count n (steps n) j)

theorem fail {b : ℕ} (hp : 0 < b) (hd : (1:ℝ) < δ*b)
    (h : steep n (steps n) (sample n i b) δ) :
    ¬ passAt n i b := by
  unfold steep at h
  rw [← trials] at h
  let j := sample n i b
  have h1 : (0:ℝ) < b := by exact_mod_cast hp
  have ht : (b:ℝ)+1 ≤ b*(1+δ) := by linarith only [hd]
  have he : ((b:ℝ)+1)*(((trials n-j:ℕ):ℝ)*count n (steps n) j) <
      b*(((j:ℝ)+1)*count n (steps n) (j+1)) := by
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left h h1)
    have hx := mul_le_mul_of_nonneg_right ht
      (show 0 ≤ ((trials n-j:ℕ):ℝ)*count n (steps n) j by positivity)
    exact hx.trans_eq (by dsimp [j];ring)
  exact not_le.mpr (by exact_mod_cast he :
    (b+1)*((trials n-j)*count n (steps n) j) < b*((j+1)*count n (steps n) (j+1)))

theorem obstruction (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Ico α (1/2:ℝ)) (he : 0 < densityE β) :
    ∃ B : ℕ, ∀ b : ℕ, B ≤ b → ∃ i : ℕ, 0 < i ∧ 5*i < b ∧
      ∀ᶠ n : ℕ in atTop, ¬ passAt n i b := by
  obtain ⟨s,t,δ,hs,ht,ht',hd,hw⟩ := persistent_of_return ha hz hb he
  obtain ⟨B,hB⟩ := sample_grid hs ht ht' hd
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨i,hi,hi',h1,h2,h3⟩ := hB b hb
  have hp : 0 < b := by omega
  refine ⟨i,hi,hi',?_⟩
  filter_upwards [hw,sample_mem hp h2 h3] with n hn hm
  exact fail hp h1 (hn _ hm)

def Samples : Prop :=
  ∀ B : ℕ, ∃ b ≥ B, ∀ i : ℕ, 0 < i → 5*i < b →
    ∀ m : ℕ, ∃ n ≥ m, passAt n i b

theorem single_of_samples
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 23/50 ≤ p) (h : Samples) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.2.eq_or_lt with he|hr
  · rw [he,density_half]
  apply le_antisymm _ (density_nonneg ⟨hp.1.1.1.trans ha.1,ha.2⟩)
  by_contra! he
  obtain ⟨B,hB⟩ := obstruction ⟨hl,hp.1.1.2⟩ hp.1.2 ⟨ha.1,hr⟩ he
  obtain ⟨b,hb,ht⟩ := h B
  obtain ⟨i,hi,hi',hm⟩ := hB b hb
  obtain ⟨m,hs⟩ := eventually_atTop.1 hm
  obtain ⟨n,hn,hu⟩ := ht i hi hi' m
  exact hs n hn hu

end
end Theory.KitaevPauli.Ring.Modal
