import ForwardExpand

/-!
# The separate counts propagate by a positive recursion
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

theorem expand_move {u v : ℕ[X]} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : Expansion x y (cf u)) (hv : Expansion x y (cf v)) (s : Fin 2) :
    Expansion (x+1) y (cf (advance s u v)) := by
  have h0 (q : ℕ[X]) : cf (X*q) 0 = 0 := by simp [cf]
  have add (r q : ℕ[X]) (i : ℕ) : cf (r+q) i = cf r i + cf q i := by simp [cf]
  have sh (r : ℕ[X]) (i : ℕ) : cf (X*r) (i+1) = cf r i := by simp [cf]
  have h1 (r : ℕ[X]) : cf (X*r) 1 = cf r 0 := sh r 0
  have h2 (r : ℕ[X]) : cf (X*r) 2 = cf r 1 := sh r 1
  have h3 (r : ℕ[X]) : cf (X*r) 3 = cf r 2 := sh r 2
  have h4 (r : ℕ[X]) : cf (X*r) 4 = cf r 3 := sh r 3
  obtain ⟨a,b,c,d,h,u0,ha,ua,hb,ub,hc,hd,p1,p2,p3,p4⟩ := hu
  obtain ⟨A,B,C,D,g,v0,hA,vA,hB,vB,hC,hD,q1,q2,q3,q4⟩ := hv
  unfold advance
  split
  · refine ⟨A,B,C,D,?_⟩
    simp only [add,h0,h1,h2,h3,h4,add_zero]
    refine ⟨g,v0,hA,?_,hB,?_,hC,hD,?_,?_,?_,?_⟩
    · linarith only [vA,hy]
    · linarith only [vB,mul_nonneg hx hy]
    · linarith only [q1]
    · linarith only [q1,q2]
    · linarith only [q2,q3]
    linarith only [q3,q4]
  refine ⟨a+cf u 0+cf v 0,b+a+A,c+b+B,d+c+C,?_⟩
  simp only [add,h0,h1,h2,h3,h4,add_zero]
  refine ⟨h,u0,by positivity,?_,by positivity,?_,by positivity,by positivity,?_,?_,?_,?_⟩
  · linarith only [ua,u0,v0,hy]
  · linarith only [ub,ua,vA]
  · linarith only [p1]
  · linarith only [p2,p1,q1]
  · linarith only [p3,p2,q2]
  linarith only [p4,p3,q3]

theorem expand_visits (n k : ℕ) (u : Config n) :
    Expansion k (sites n^k) (cf (visits n k u)) := by
  induction k generalizing u with
  | zero =>
    refine ⟨0,0,0,0,?_⟩
    simp [cf,visits,targets_le]
  | succ k ih =>
    rw [visits,pow_succ',Nat.cast_add_one]
    have hn := sites_pos n
    simpa only [Fintype.card_fin,sites] using expand_sum
      (fun j : Fin (n+3) => expand_move (Nat.cast_nonneg k) (pow_nonneg hn.le _)
        (ih u) (ih (turn j u)) (u.1 j))

theorem expand_D (n k : ℕ) : Expansion k 1 (D n k) := by
  have hn := sites_pos n
  have he : Expansion k (sites n^(k+1)) (cf (returns n k)) := by
    rw [returns,pow_succ']
    simpa only [Fintype.card_fin,sites] using expand_sum
      (fun i => expand_visits n k (point i))
  have d : D n k = fun i => cf (returns n k) i / sites n^(k+1) :=
    funext fun i => D_ratio n k i
  rw [d]
  simpa only [div_self (pow_pos hn (k+1)).ne'] using expand_scale he (pow_pos hn (k+1))


end
end Theory.KitaevPauli.Ring.Forward
