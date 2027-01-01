import GreenStreamRate

/-!
# Reducing a single transition to the streamed coefficient test
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenStream
open UnsolvedTargets Single GreenRows GreenPower GreenHalf
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

variable {d : ℕ} {q : ℕ → ℝ} {w : ℕ → ℕ → ι → ℝ}

theorem success (hr : Rows label Z V) (h : Stream Z V d k q w)
    (hc : Change (GreenHalf.compare n k (Green.poly d q) (Green.poly d (last label w k)))) :
    Success n k :=
  ⟨_,_,fun _ hy => h.pos hy,fun _ ha => scalar hr h ha,hc⟩

def Valid (n k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (label : Survival.Config n → ι) (Z V : Matrix ι ι ℝ)
    (d : ℕ) (q : ℕ → ℝ) (w : ℕ → ℕ → ι → ℝ),
    Rows label Z V ∧ Stream Z V d k q w ∧
    Change (GreenHalf.compare n k (Green.poly d q) (Green.poly d (last label w k)))

theorem Valid.success (h : Valid n k) : Success n k := by
  obtain ⟨ι,fi,de,label,Z,V,d,q,w,hr,hs,hc⟩ := h
  exact GreenStream.success hr hs hc

theorem single {p : ℝ}
    (h : ∀ r, ∃ n k d, Enough n k d r ∧ Valid n k)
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
  apply zero ha'
  intro r
  obtain ⟨n,k,d,hs,hv⟩ := h r
  refine ⟨n,k,d,hs,hv.success.transfer hp' ha' hlt ?_⟩
  exact (one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num)).trans (large_score hp' hp.1.2 _ _)

end
end Theory.KitaevPauli.Ring.GreenStream
