import MarkRunForce

/-!
# A whole block of failures is necessary on every sufficiently large ring
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

def width (β d : ℝ) : ℝ := (1-2*β)*d/3

theorem necessary (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Ico α (1/2:ℝ)) (n : ℕ) (hd : d ∈ Icc 0 1) (he : d ≤ densityE β)
    (ht : 25 ≤ ((n+3:ℕ):ℝ)*densityE β) :
    ∃ j, index n β ≤ j ∧ j < index n α ∧
      ∀ l : ℕ, j ≤ l → (l:ℝ) ≤ j + width β d * steps n → jump n (steps n) l := by
  obtain ⟨j,hj,hu,hr⟩ := force ha hz hb n ⟨hd.1,he⟩ ht
  have hs := index_short n (transform_mem ha)
  have hi := index_right n (1-2*β)
  have hl : (focus n (1-2*β):ℝ) ≤ j := by exact_mod_cast (show focus n (1-2*β) ≤ j from hj)
  have hv : 5*j ≤ steps n := by unfold index at hu; omega
  have hw : 2*(steps n:ℝ)*(1-2*β) ≤ j+1 := by linarith only [hl,hi,hb.2]
  exact ⟨j,hj,hu,fun _ h g => block n (steps_ge n) hv
    (by linarith [hb.1,ha.1]) hd hw hr h g⟩

def Gaps : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ n ≥ m,
    ∀ j : ℕ, 5*j ≤ steps n → ∃ l : ℕ, j ≤ l ∧ (l:ℝ) ≤ j + δ*steps n ∧ ¬ jump n (steps n) l

theorem single_of_gaps (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 11/24 ≤ p) (h : Gaps) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.2.eq_or_lt with he|hr
  · rw [he,density_half]
  apply le_antisymm _ (density_nonneg ⟨hp.1.1.1.trans ha.1,ha.2⟩)
  by_contra! ht
  have h1 : 0 < width a (min 1 (densityE a)) :=
    div_pos (mul_pos (by linarith) (lt_min zero_lt_one ht)) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (25/densityE a)
  obtain ⟨n,hn,hg⟩ := h _ h1 m
  have he : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  have hc : p ∈ Icc (11/24:ℝ) (1/2) := ⟨hl,hp.1.1.2⟩
  obtain ⟨j,_,hu,hj⟩ := necessary hc hp.1.2 ⟨ha.1,hr⟩ n
    ⟨(lt_min zero_lt_one ht).le,min_le_left _ _⟩ (min_le_right _ _)
    ((div_lt_iff₀ ht).mp (hm.trans_le he)).le
  have hh : 5*index n p ≤ steps n := index_short n (transform_mem hc)
  obtain ⟨l,hg,hw,hf⟩ := hg j (by omega)
  exact hf (hj l hg hw)

end
end Theory.KitaevPauli.Ring.MarkRun
