import HitTest

/-!
# Routing to a singleton by a subset of sites
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def mark (j : Fin (n+3)) : Bits (n+3) := pairFlip (j+1) 0

theorem mark_step (j : Fin (n+3)) (x : Bits (n+3)) : pairFlip (j+1) x = x + mark j := by
  ext i
  simp only [Pi.add_apply,mark,pairFlip,flip,Pi.zero_apply]
  split_ifs <;> simp [add_assoc]

theorem doubled (x : Bits (n+3)) : x+x=0 := by
  funext i
  change x i + x i = 0
  exact (show ∀ z : Fin 2, z+z=0 by decide) _

def route (T : Finset (Fin (n+3))) : Bits (n+3) :=
  (point (0:Fin (n+3))).1 + ∑ i ∈ T, mark i

theorem join (j : Fin (n+3)) (h : j ∉ T) :
    pairFlip (j+1) (route T) = route (insert j T) := by
  rw [mark_step,route,route,Finset.sum_insert h]
  ac_rfl

theorem drop (j : Fin (n+3)) (h : j ∈ T) :
    pairFlip (j+1) (route T) = route (T.erase j) := by
  have hh := join j (Finset.notMem_erase j T)
  rw [Finset.insert_erase h,mark_step] at hh
  rw [mark_step,← hh,add_assoc,doubled,add_zero]

theorem routes (u : Config n) : ∃ T, u.1 = route T := by
  let P : Bits (n+3) → Prop := fun x => negative x ∧ ∃ T, x = route T
  have h (j : Fin (n+3)) (x) (hx : P x) (_ : x j = 0) : P (pairFlip (j+1) x) := by
    obtain ⟨hn,T,rfl⟩ := hx
    refine ⟨by simpa only [negative,parity_pair] using hn,?_⟩
    by_cases hj : j ∈ T
    · exact ⟨_,drop j hj⟩
    exact ⟨_,join j hj⟩
  have hz : P (point 0).1 := ⟨(point _).2,∅,by simp [route]⟩
  exact (connected (by omega) h (fun _ hh => hh.1) hz u.2).2

end
end Theory.KitaevPauli.Ring.Trail
