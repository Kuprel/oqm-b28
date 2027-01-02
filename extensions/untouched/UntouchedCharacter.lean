import FirstHitCompare

/-! Products of spin signs on the odd sector. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
abbrev Site (n : ℕ) := Fin (n+3)
abbrev Mask (n : ℕ) := Finset (Site n)

open Polynomial

def charAt (s : Mask n) (x : Bits (n+3)) := ∏ i ∈ s, -z (x i)
def phase (s : Mask n) (u : Config n) := charAt s u.1
def swapBit (s : Mask n) (i : Site n) : Mask n :=
  if i ∈ s then s.erase i else insert i s

theorem swap_size (s : Mask n) (i : Site n) : (swapBit s i).card ≤ s.card+1 := by
  unfold swapBit
  split
  · exact Finset.card_erase_le.trans (Nat.le_succ _)
  · exact Finset.card_insert_le _ _

theorem phase_empty (u : Config n) : phase ∅ u = 1 := by simp [phase,charAt]

theorem phase_swap (s : Mask n) (i : Site n) (u : Config n) :
    phase (swapBit s i) u = (-z (u.1 i)) * phase s u := by
  unfold phase charAt swapBit
  by_cases h : i ∈ s
  · rw [ite_eq_left h,← Finset.mul_prod_erase _ _ h,← mul_assoc,neg_mul_neg,z_sq,one_mul]
  · rw [ite_eq_right h,Finset.prod_insert h]

theorem char_flip (s : Mask n) (i : Site n) (x : Bits (n+3)) :
    charAt s (flip i x) = (if i ∈ s then -1 else 1)*charAt s x := by
  have h (j : Site n) : -z (flip i x j) = (if i = j then -1 else 1)*(-z (x j)) := by
    by_cases he : i = j
    · subst j
      simp [z_flip]
    rw [flip_other (Ne.symm he),ite_eq_right he,one_mul]
  simp only [charAt,h,Finset.prod_mul_distrib,Finset.prod_ite_eq]

theorem phase_turn (s : Mask n) (v : Site n) :
    (∀ u, phase s (turn v u) = phase s u) ∨ (∀ u, phase s (turn v u) = -phase s u) := by
  simp only [phase,turn,pairFlip,char_flip]
  split_ifs <;> simp

def pair (a b : Site n) (u : Config n) : Config n :=
  ⟨flip a (flip b u.1),by simp only [negative,parity_flip,neg_neg];exact u.2⟩

theorem pair_twice (a b : Site n) (u : Config n) : pair a b (pair a b u) = u := by
  apply Subtype.ext
  funext v
  simp only [pair,flip]
  split_ifs <;> simp [add_assoc,show (1 : Fin 2) + 1 = 0 by decide]

theorem initial (s : Mask n) (hs : s.card < n+3) : 0 ≤ ∑ u, phase s u := by
  rcases s.eq_empty_or_nonempty with h|⟨a,ha⟩
  · subst s
    exact Finset.sum_nonneg fun u _ => by rw [phase_empty];norm_num
  have hc : s.card < (Finset.univ : Mask n).card := by
    simpa only [Finset.card_univ,Fintype.card_fin] using hs
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have he : (∑ u, phase s (pair a b u)) = ∑ u, phase s u :=
    Equiv.sum_comp (Function.Involutive.toPerm (pair a b) (pair_twice a b)) _
  have hf (u) : phase s (pair a b u) = -phase s u := by
    simp [phase,pair,char_flip,ha,hb]
  simp only [hf,Finset.sum_neg_distrib] at he
  linarith

end
end Theory.KitaevPauli.Ring.Untouched
