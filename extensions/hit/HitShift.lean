import HitKernel

/-!
# Rotation invariance of the singleton weights
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h x y α β d : ℝ}

def roll (a : Fin (n+3)) (x : Config n) : Config n :=
  ⟨fun i => x.1 (i+a),by
    unfold negative paritySign
    exact (Equiv.prod_comp (Equiv.addRight a) (fun j => -z (x.1 j))).trans x.2⟩

theorem roll_inj (a : Fin (n+3)) : Function.Injective (roll a) := by
  intro x y h
  apply Subtype.ext
  funext j
  have hh := congrArg (fun u : Config n => u.1 (j-a)) h
  simpa only [roll,sub_add_cancel] using hh

theorem roll_point (a i : Fin (n+3)) : roll a (point (i+a)) = point i := by
  apply Subtype.ext
  funext j
  simp [roll,point,flip,vac]

theorem roll_turn (a j : Fin (n+3)) (x : Config n) :
    turn j (roll a x) = roll a (turn (j+a) x) := by
  apply Subtype.ext
  funext i
  have h₁ : j+a+1=j+1+a := by ac_rfl
  have h₂ : j+1+a+1=j+1+1+a := by ac_rfl
  simp [turn,roll,pairFlip,flip,h₂,h₁]

def Invariant (v : Vec n) : Prop := ∀ a : Fin (n+3), ∀ x, v (roll a x) = v x

theorem Invariant.common {v : Vec n} (h : Invariant v) (i : Fin (n+3)) :
    v (point i) = v (point 0) := by
  simpa only [zero_add] using (h i (point (0+i))).symm.trans
    (congrArg v (roll_point i 0))

theorem invariant_singles (n : ℕ) : Invariant (singles n) := by
  intro a x
  rw [singles,singles,← Equiv.sum_comp (Equiv.addRight a) (fun i => if point i = x then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have h : point i = roll a x ↔ point (i+a) = x := by
    rw [← (roll_inj a).eq_iff (a := point (i+a)) (b := x),roll_point]
  simp only [h,Equiv.coe_addRight]
  split <;> simp_all

theorem Invariant.step {v : Vec n} (h : Invariant v) (α : ℝ) : Invariant (Hit.step α v) := by
  intro a x
  rw [Hit.step,Pi.smul_apply,Pi.smul_apply,kernel_row,kernel_row]
  congr 1
  apply Finset.sum_equiv (Equiv.addRight a) (fun _ => by simp)
  intro j _
  rw [roll_turn,h a,h a]
  rfl

end
end Theory.KitaevPauli.Ring.Hit
