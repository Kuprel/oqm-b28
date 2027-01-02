import UntouchedPropagation

/-! Reading the two marked step counts against a product of spin signs. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def tally (a : Two) (i j : ℕ) (f : Two) := (cell (a*f) i j : ℝ)
def freq (n k : ℕ) (a : Two) (i j : ℕ) (u : Config n) :=
  tally a i j (build X (C X) (fun _ => 1) k u)

theorem tally_add (a : Two) (i j : ℕ) (f g : Two) :
    tally a i j (f+g) = tally a i j f + tally a i j g := by
  unfold tally
  rw [mul_add,add_cell,Nat.cast_add]

theorem tally_sum {ι : Type} [Fintype ι] (a : Two) (i j : ℕ) (f : ι → Two) :
    tally a i j (∑ v, f v) = ∑ v, tally a i j (f v) := by
  simp only [tally,Finset.mul_sum,cell,finsetSum_coeff,Nat.cast_sum]

theorem tally_step (u : Config n) (v : Site n) (f : Config n → Two) (a : Two) (i j : ℕ) :
    tally a i j (paint X (C X) (u.1 v) (u.1 (v+1)) (f u) (f (turn v u))) =
      plain v (fun w => tally a i j (f w)) u +
      (if u.1 v = 0 then 0 else tally (a*X) i j (f u)+tally (a*C X) i j (f u)) +
      (if u.1 (v+1) = 0 then tally (a*X) i j (f (turn v u))
                         else tally (a*C X) i j (f (turn v u))) := by
  unfold plain paint
  split_ifs <;>
    simp only [add_mul,one_mul,tally,mul_assoc,mul_add,add_cell,Nat.cast_add] <;> ring

theorem freq_succ (n k : ℕ) (a : Two) (i j : ℕ) (u : Config n) :
    freq n (k+1) a i j u = ∑ v,
      (plain v (freq n k a i j) u + along v (freq n k (a*X) i j) u +
         against v (freq n k (a*C X) i j) u) := by
  let b := fun v : Site n =>
    if u.1 v = 0 then 0 else freq n k (a*X) i j u + freq n k (a*C X) i j u
  have hb : (∑ v, b v) = ∑ v, b (v+1) := (Equiv.sum_comp (Equiv.addRight 1) b).symm
  change tally a i j (build X (C X) (fun _ => 1) (k+1) u) = _
  rw [build,tally_sum]
  simp only [tally_step]
  have hh : (∑ v, if u.1 v = 0 then 0 else
      tally (a*X) i j (build X (C X) (fun _ => 1) k u) +
      tally (a*C X) i j (build X (C X) (fun _ => 1) k u)) = ∑ v, b (v+1) := hb
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hh,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold b along against freq
  split <;> ring

theorem readout_succ (s : Mask n) (k : ℕ) (a : Two) (i j : ℕ) :
    readout s (freq n (k+1) a i j) =
      ∑ v, Triple s v (freq n k a i j) (freq n k (a*X) i j) (freq n k (a*C X) i j) := by
  unfold Triple readout
  simp only [freq_succ,Finset.mul_sum,← Finset.sum_add_distrib,mul_add]
  rw [Finset.sum_comm]

end
end Theory.KitaevPauli.Ring.Untouched
