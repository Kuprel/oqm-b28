import GreenHalfColumn

/-!
# A sufficient polynomial test on unbounded sizes
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenHalf
open UnsolvedTargets Single GreenRows GreenPower
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

def Success (n k : ℕ) : Prop := ∃ D R, Data n k D R

theorem Success.transfer (h : Success n k) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (hs : 1 ≤ score n k a) : 1 ≤ score n k b := by
  obtain ⟨_,_,hw⟩ := h
  exact hw.transfer ha hb hab hs

theorem half_success {p : ℝ → ℝ} {v : ℝ → ℕ → ι → ℝ}
    (hi : Inputs label Z V ((k+1)/2) p v)
    (hc : Change (compare n k (fun y => p y^k)
      (numerator label v (k/2) ((k+1)/2)))) : Success n k :=
  ⟨_,_,halves hi hc⟩

theorem short {p : ℝ} (h : ∀ m : ℕ, ∃ d ≥ m, ∃ n k, Short n k d ∧ Success n k)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.1.eq_or_lt with he|hlt
  · exact he ▸ hp.1.2
  rcases ha.2.eq_or_lt with he|hr
  · rw [he]
    exact density_half
  have hp' : p ∈ Ioo (0:ℝ) (1/2) := ⟨hpos,hlt.trans hr⟩
  have ha' : a ∈ Ioo (0:ℝ) (1/2) := ⟨hpos.trans hlt,hr⟩
  apply zero_of_short ha'
  intro m
  obtain ⟨d,hd,n,k,hs,hv⟩ := h m
  refine ⟨d,hd,n,k,hs,hv.transfer hp' ha' hlt ?_⟩
  exact (one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num)).trans (large_score hp' hp.1.2 _ _)

theorem single {p : ℝ} (h : ∀ m : ℕ, ∃ n ≥ m, Success n (n+3))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  rw [criterion hp hpos]
  intro a b ha hab hb m
  obtain ⟨n,hn,hv⟩ := h m
  exact ⟨n,hn,hv.transfer ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab⟩

end
end Theory.KitaevPauli.Ring.GreenHalf
