import SurvivalMass
import RingComparison

/-!
# An integer walk on the configurations of odd occupation

A site is occupied when its bit is zero. The ordinary move stays put at
an empty site and otherwise flips the next two bits. A marked move can
flip at any site, with two extra stationary choices at each empty site.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y z α β : ℝ}

abbrev Config (n : ℕ) := {x : Bits (n+3) // negative x}
abbrev Table (n : ℕ) := Matrix (Config n) (Config n) ℝ

instance populated (n : ℕ) : Nonempty (Config n) := ⟨⟨ref n,ref_neg n⟩⟩

def turn (j : Fin (n+3)) (u : Config n) : Config n :=
  ⟨pairFlip (j+1) u.1,by simpa only [negative,parity_pair] using u.2⟩

theorem turn_twice (j : Fin (n+3)) (u : Config n) : turn j (turn j u) = u := by
  apply Subtype.ext
  change pairFlip (j+1) (pairFlip (j+1) u.1) = u.1
  unfold pairFlip
  funext k
  simp only [flip]
  split_ifs <;> simp [add_assoc, show (1 : Fin 2) + 1 = 0 by decide]

theorem turn_same (j : Fin (n+3)) (u : Config n) : (turn j u).1 j = u.1 j := by
  have h1 : (1 : Fin (n+3)) ≠ 0 := by
    have e : (1 : Fin (n+3)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    exact Fin.val_ne_zero_iff.mp (by omega)
  have h2 : (2 : Fin (n+3)) ≠ 0 := by
    have e : (2 : Fin (n+3)).val = 2 := Nat.mod_eq_of_lt (show 2 < n+3 by omega)
    exact Fin.val_ne_zero_iff.mp (by omega)
  have hj : j ≠ j+1 := fun h => h1 (add_eq_left.mp h.symm)
  have hk : j ≠ j+1+1 := by
    rw [add_assoc,one_add_one_eq_two]
    exact fun h => h2 (add_eq_left.mp h.symm)
  exact (flip_other hk _).trans (flip_other hj _)

def idle (s : ℝ) (b : Fin 2) : ℝ := if b = 0 then 0 else 1+2*s
def jump (s : ℝ) (b : Fin 2) : ℝ := if b = 0 then 1+s else s

def kernel (s : ℝ) (n : ℕ) : Table n := Matrix.of fun u v =>
  ∑ j : Fin (n+3), ((if u = v then idle s (u.1 j) else 0) +
    (if turn j u = v then jump s (u.1 j) else 0))

theorem kernel_nonneg (hs : 0 ≤ s) (n : ℕ) (u v : Config n) : 0 ≤ kernel s n u v := by
  rw [kernel,of_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  unfold idle jump
  split_ifs <;> positivity

theorem kernel_symm (s : ℝ) (n : ℕ) : (kernel s n)ᵀ = kernel s n := by
  ext u v
  rw [transpose_apply,kernel,of_apply,of_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) ?_ ?_
  · by_cases h : v = u
    · subst v; rfl
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  by_cases h : turn j u = v
  · subst v
    simp only [turn_twice,turn_same,ite_true]
  have h' : turn j v ≠ u := fun e => h (e ▸ turn_twice j v)
  rw [ite_eq_right h,ite_eq_right h']

theorem kernel_row (s : ℝ) (u : Config n → ℝ) (v : Config n) :
    (kernel s n *ᵥ u) v = ∑ j : Fin (n+3),
      (idle s (v.1 j) * u v + jump s (v.1 j) * u (turn j v)) := by
  rw [mulVec,dotProduct]
  simp only [kernel,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

end
end Theory.KitaevPauli.Ring.Survival
