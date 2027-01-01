import ConeLimitMean

/-!
# Centering the local energy contribution
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

def cell (a s p q : ℝ) : ℝ :=
  ((1-a)^2+a^2)/2 + a*(1-a)*s - a*(1-a+a*s)*p*q

def mean (a : ℝ) : ℝ := cell a (-(3/5)) (4/5) (4/5)

theorem means : mean (5/11) = 29/1210 ∧ mean (1/2) = 9/250 := by
  norm_num [mean,cell]

variable [NeZero N]

def step (a : ℝ) (i : Fin N) (x : Bits N) : ℝ :=
  cell a (z (x i)) (factor (x (i+1))) (factor (x (i+1+1)))

def centered (a : ℝ) (i : Fin N) (x : Bits N) : ℝ :=
  step a i x - mean a

theorem centered_bound (ha : a = 5/11 ∨ a = 1/2) (i : Fin N) (x : Bits N) :
    |centered a i x| ≤ 2 := by
  unfold centered step
  generalize x i = s
  generalize x (i+1) = p
  generalize x (i+1+1) = q
  rcases ha with rfl|rfl <;> fin_cases s <;> fin_cases p <;> fin_cases q <;>
    norm_num [mean,cell,z,factor]

theorem next2 (hN : 2 < N) (i : Fin N) : i+1+1 ≠ i := by
  intro e
  rw [add_assoc] at e
  have g : (1 : Fin N)+1 = 0 := add_eq_left.mp e
  have a := congrArg Fin.val g
  rw [Fin.val_add,Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < N),
    Nat.mod_eq_of_lt (by omega : 1+1 < N)] at a
  omega

theorem centered_avg (hN : 2 < N) (a : ℝ) (i : Fin N)
    (f : Bits N → ℝ) (h : ∀ x, f (flip i x) = f x)
    (h1 : ∀ x, f (flip (i+1) x) = f x) (h2 : ∀ x, f (flip (i+1+1) x) = f x) :
    avg (fun x => centered a i x * f x) = 0 := by
  let g := fun x : Bits N => factor (x (i+1+1)) * f x
  let d := fun x : Bits N => factor (x (i+1)) * g x
  have e : avg d = (4/5) * ((4/5) * avg f) := by
    have eq (x : Bits N) : g (flip (i+1) x) = g x := by
      unfold g
      rw [flip_other (succ_ne (by omega) (i+1)),h1]
    exact (average_factor (i+1) g eq).trans (congrArg ((4/5:ℝ) * ·)
      (average_factor (i+1+1) f h2))
  have hd (x : Bits N) : d (flip i x) = d x := by
    unfold d g
    rw [flip_other (succ_ne (by omega) i),flip_other (next2 hN i),h]
  calc
    _ = (((1-a)^2+a^2)/2 - mean a) * avg f +
          a*(1-a) * avg (fun x => z (x i) * f x) -
          a*(1-a) * avg d - a^2 * avg (fun x => z (x i) * d x) := by
        simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold centered step cell d g
        ring
    _ = 0 := by
        rw [average_z i f h,average_z i d hd,e]
        unfold mean cell
        ring

end
end Theory.KitaevPauli.Ring.ConeLimit
