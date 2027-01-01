import ModalLift

/-!
# One interval of fractions fails uniformly on all sufficiently large rings
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

def Persistent : Prop :=
  ∃ s t δ : ℝ, 0 < s ∧ s < t ∧ t < 1/5 ∧ 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ∈ Icc (s*steps n) (t*steps n) →
      steep n (steps n) l δ

theorem Contact.persistent (H : Contact a x g) : Persistent := by
  let δ := g*x*(1-x)/40
  let w := centerAt g x
  have hx := H.left.trans H.inner.1
  have hy := H.inner.2
  have hg := H.rate.1
  have hu : 0 < 1-x := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2*x+40*δ = w := by unfold w centerAt δ; ring
  have hv : w+4*δ < 1/5 := by
    have hm := mul_le_mul H.rate.2 hy.le hx.le (show (0:ℝ) ≤ 1/20 by norm_num)
    have hl : g*x*(1-x) ≤ g*x := mul_le_of_le_one_right (by positivity) (by linarith)
    unfold w centerAt δ
    linarith only [hy,hm,hl]
  refine ⟨w+2*δ,w+4*δ,δ,by linarith,by linarith,hv,hd,?_⟩
  filter_upwards [H.near hd,large hd] with n hn hn'
  have h0 : (3:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ n+3 by omega)
  have hw : 1 < δ*(steps n:ℝ) := by linarith only [hn',h0]
  obtain ⟨j,P⟩ := exists_peak n x
  have hi := hn j P
  cases j with
  | zero =>
    have hp : 0 < w-δ := by linarith
    have hs : 0 ≤ (w-δ)*(steps n:ℝ) := by positivity
    exact False.elim ((show ¬(w-δ)*(steps n:ℝ) < ((0:ℕ):ℝ) by simpa using not_lt.mpr hs) hi.1)
  | succ j =>
    intro l hl
    exact after P ⟨hx,hy.le⟩ hd hw he hi hv hl

theorem persistent_of_return (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Ico α (1/2:ℝ)) (he : 0 < densityE β) : Persistent := by
  obtain ⟨x,g,H⟩ := touch ha hz hb he
  exact H.persistent

end
end Theory.KitaevPauli.Ring.Modal
