import EscapeSite

/-! How far can the rightmost occupied site move? -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem two_hits (i : Site n) : i+1 ≠ i ∧ i+1+1 ≠ i ∧ i+1+1 ≠ i+1 := by
  have h : (1 : Site n) ≠ 0 := by
    have e : (1 : Site n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    exact Fin.val_ne_zero_iff.mp (by omega)
  have h' : (1 : Site n)+1 ≠ 0 := by
    have e : (1 : Site n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    have t : (1 : Site n) < Fin.last (n+2) := by
      change (1 : Site n).val < n+2
      omega
    exact Fin.val_ne_zero_iff.mp (by rw [Fin.val_add_one_of_lt t];omega)
  exact ⟨fun e => h (add_eq_left.mp e),
    fun e => h' (add_eq_left.mp ((add_assoc i 1 1).symm.trans e)),fun e => h (add_eq_left.mp e)⟩

theorem spared (u : Config n) (i j : Site n) (h : i ≠ j+1) (h' : i ≠ j+1+1) :
    (go u j).1 i = u.1 i := by
  unfold go
  split
  · change flip (j+1+1) (flip (j+1) u.1) i = _
    rw [flip_other h',flip_other h]
  · rfl

theorem reach (u : Config n) (j : Site n) (h : u.1 j = 0) (h' : u.1 (j+1+1) = 1) :
    (go u j).1 (j+1+1) = 0 := by
  rw [go,ite_eq_left h]
  change flip (j+1+1) (flip (j+1) u.1) (j+1+1) = _
  rw [flip_same,flip_other (two_hits j).2.2,h']
  decide

theorem jump (b i : Site n) (h : u.1 i = 0) (he : pos b i = front b u)
    (hc : front b u ≤ n) : front b u + 2 ≤ front b (go u i) := by
  have h1 := pos_next b i (by omega)
  have h2 := pos_next b (i+1) (by omega)
  have ht := before b (go u i) _ (reach u i h (past b u _ (by omega)))
  omega

theorem step (b i : Site n) (h : u.1 i = 0) (he : pos b (i+1) = front b u)
    (hc : front b u ≤ n) : front b u + 1 ≤ front b (go u i) := by
  have h2 := pos_next b (i+1) (by omega)
  have ht := before b (go u i) _ (reach u i h (past b u _ (by omega)))
  omega

theorem retract (b j : Site n) (u : Config n) : front b u ≤ front b (go u j) + 2 := by
  obtain ⟨i,hi,he⟩ := rightmost b u
  have hj : pos b j ≤ front b (go u j) ∨ go u j = u := by
    by_cases h : u.1 j = 0
    · exact Or.inl (before b _ j ((spared u j j (two_hits j).1.symm (two_hits j).2.1.symm).trans h))
    · exact Or.inr (ite_eq_right h)
  rcases hj with hj|hj
  · have h1 := pos_bound b j
    have h2 := pos_bound b (j+1)
    by_cases a : i = j+1
    · rw [a] at he
      omega
    by_cases a' : i = j+1+1
    · rw [a'] at he
      omega
    have h0 := before b _ i ((spared u i j a a').trans hi)
    omega
  · rw [hj];omega

theorem retract_one (b j : Site n) (h : u.1 (j+1) ≠ 0) (he : pos b (j+1+1) = front b u) :
    front b u ≤ front b (go u j) + 1 := by
  by_cases hj : u.1 j = 0
  · have ha : (go u j).1 (j+1) = 0 := by
      rw [go,ite_eq_left hj]
      change flip (j+1+1) (flip (j+1) u.1) (j+1) = _
      rw [flip_other (two_hits j).2.2.symm,flip_same]
      revert h
      generalize u.val (j+1) = z
      fin_cases z <;> decide
    have h0 := before b _ _ ha
    have h1 := pos_bound b (j+1)
    omega
  · rw [go,ite_eq_right hj];omega

end
end Theory.KitaevPauli.Ring.Escape
