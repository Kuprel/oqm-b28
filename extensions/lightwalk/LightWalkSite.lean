import UntouchedRange

/-! The two motions of a set of sites. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def hit (S : Mask n) (v : Site n) : Bool :=
  decide ((v+1 ∈ S) ↔ (v+1+1 ∈ S))

def motion (v : Site n) (S : Mask n) :=
  if hit S v then S else swapBit S v

def weight (a : ℝ) (S : Mask n) (v : Site n) :=
  if hit S v then (1:ℝ) else a

theorem swap_twice (v : Site n) : Function.Involutive (fun S : Mask n => swapBit S v) := by
  intro S
  by_cases h : v ∈ S
  · simp [swapBit,h]
  · simp [swapBit,h]

theorem hit_swap (S : Mask n) (v : Site n) : hit (swapBit S v) v = hit S v := by
  have h1 : v+1 ≠ v := fun e => one_ne_zero (add_eq_left.mp e)
  have h2 : v+1+1 ≠ v := by
    rw [add_assoc]
    have hn : (1:Site n)+1 ≠ 0 := by
      rw [one_add_one_eq_two]
      exact Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (show 2 < n+3 by omega)])
    exact fun e => hn (add_eq_left.mp e)
  by_cases h : v ∈ S <;> simp [hit,swapBit,h,h1,h2]

theorem motion_twice (v : Site n) : Function.Involutive (motion v) := by
  intro S
  by_cases h : hit S v
  · simp [motion,h]
  · have he : swapBit (swapBit S v) v = S := swap_twice v S
    simp [motion,h,hit_swap,he]

theorem motion_size (v : Site n) (S : Mask n) : (motion v S).card ≤ S.card+1 := by
  unfold motion
  split
  · omega
  · exact swap_size _ _

theorem hit_phase (S : Mask n) (v : Site n) (h : hit S v) (u : Config n) :
    phase S (turn v u) = phase S u := by
  simp only [hit,decide_eq_true_eq] at h
  simp only [phase,turn,pairFlip,char_flip,h]
  split <;> ring

theorem miss_phase (S : Mask n) (v : Site n) (h : ¬hit S v) (u : Config n) :
    phase S (turn v u) = -phase S u := by
  simp only [hit,decide_eq_true_eq] at h
  simp only [phase,turn,pairFlip,char_flip]
  split_ifs <;> first | (exfalso; tauto) | ring

end
end Theory.KitaevPauli.Ring.LightWalk
