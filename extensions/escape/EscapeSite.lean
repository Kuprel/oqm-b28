import FirstHitCompare

/-! A rightmost occupied site relative to each choice of cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

abbrev Site (n : ℕ) := Fin (n+3)
def pos (b i : Site n) := (i-b).val

def occupied (u : Config n) := Finset.univ.filter (fun i => u.1 i = 0)
def front (b : Site n) (u : Config n) := (occupied u).sup (pos b)
def go (u : Config n) (i : Site n) := if u.1 i = 0 then turn i u else u

theorem has_site (u : Config n) : (occupied u).Nonempty := by
  by_contra h
  have hv : u.1 = vac n := by
    funext i
    have hn : u.1 i ≠ 0 := fun hi => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    change u.1 i = 1
    revert hn
    generalize u.val i = z
    fin_cases z <;> decide
  have hu := u.2
  rw [negative,hv,vac_eq,parity_vacuum] at hu
  norm_num at hu

theorem rightmost (b : Site n) (u : Config n) :
    ∃ i, u.1 i = 0 ∧ pos b i = front b u := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ (has_site u) (pos b)
  exact ⟨i,(Finset.mem_filter.mp hi).2,he.symm⟩

theorem before (b : Site n) (u : Config n) (i : Site n) (h : u.1 i = 0) :
    pos b i ≤ front b u := Finset.le_sup (f := pos b)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩ : i ∈ occupied u)

theorem past (b : Site n) (u : Config n) (i : Site n) (h : front b u < pos b i) :
    u.1 i = 1 := by
  have hn : u.1 i ≠ 0 := fun e => (before b u i e).not_gt h
  revert hn
  generalize u.val i = z
  fin_cases z <;> decide

theorem pos_next (b i : Site n) (h : pos b i < n+2) :
    pos b (i+1) = pos b i + 1 := by
  have hi : i-b < Fin.last (n+2) := h
  unfold pos
  rw [show i+1-b = i-b+1 by abel, Fin.val_add_one_of_lt hi]

theorem pos_bound (b i : Site n) : pos b (i+1) ≤ pos b i + 1 := by
  unfold pos
  rw [show i+1-b = i-b+1 by abel, Fin.val_add_one]
  split <;> omega

theorem front_point (b i : Site n) : front b (point i) = pos b i := by
  obtain ⟨a,ha,he⟩ := rightmost b (point i)
  have h : a = i := by
    by_contra e
    change flip i (vac n) a = 0 at ha
    rw [flip_other e] at ha
    exact one_ne_zero ha
  exact he.symm.trans (congrArg (pos b) h)

end
end Theory.KitaevPauli.Ring.Escape
