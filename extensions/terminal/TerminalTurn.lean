import TerminalCounts

/-!
# Invariance under a turn and equal occupation counts
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def swapSites (i : Fin (n+3)) : Equiv.Perm (Config n) :=
  ⟨turn i,turn i,turn_twice i,turn_twice i⟩

theorem turn_sum (i : Fin (n+3)) (u : Config n → ℝ) :
    ∑ w, u (turn i w) = ∑ w, u w :=
  Equiv.sum_comp (swapSites i) u

theorem plain_dual (i : Fin (n+3)) (u v : Config n → ℝ) :
    ∑ w, u w * plain i v w = ∑ w, plain i u w * v w := by
  let f (w : Config n) := if w.1 i = 0 then u w * v (turn i w) else (0:ℝ)
  have hs (w : Config n) : u w * plain i v w - plain i u w * v w = f w - f (turn i w) := by
    simp only [plain,f,turn_same,turn_twice]
    split <;> simp
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  simp_rw [hs]
  rw [Finset.sum_sub_distrib,turn_sum,sub_self]

theorem stamp_dual (i : Fin (n+3)) (u v : Config n → ℝ) :
    ∑ w, u w * stamp i v w = ∑ w, stamp i u w * v w := by
  let f (w : Config n) := u w * v (turn i w)
  have hs (w : Config n) : u w * stamp i v w - stamp i u w * v w = f w - f (turn i w) := by
    simp only [stamp,f,turn_twice]
    split <;> ring
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  simp_rw [hs]
  rw [Finset.sum_sub_distrib,turn_sum,sub_self]

theorem turn_before (i : Fin (n+3)) (w : Config n) :
    (turn (i-1) w).1 i = w.1 i + 1 := by
  have h1 : (1 : Fin (n+3)) ≠ 0 := by
    have e : (1 : Fin (n+3)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    exact Fin.val_ne_zero_iff.mp (by omega)
  have hj : i ≠ i+1 := fun h => h1 (add_eq_left.mp h.symm)
  change pairFlip (i-1+1) w.1 i = _
  rw [sub_add_cancel]
  unfold pairFlip flip
  simp [hj,add_comm]

theorem balanced (i : Fin (n+3)) (z : ℝ) :
    (∑ w : Config n, if w.1 i = 0 then (0:ℝ) else 2*z) =
      ∑ _ : Config n, z := by
  let f (w : Config n) : ℝ := if w.1 i = 0 then 0 else 2*z
  have h (w : Config n) : f w + f (turn (i-1) w) = z+z := by
    simp only [f,turn_before]
    generalize w.1 i = b
    fin_cases b <;> norm_num <;> ring
  have a := Finset.sum_congr (s₂ := Finset.univ) rfl (fun w _ => h w)
  rw [Finset.sum_add_distrib,turn_sum,Finset.sum_add_distrib] at a
  change ∑ w, f w = _
  linarith only [a]

end
end Theory.KitaevPauli.Ring.Terminal
