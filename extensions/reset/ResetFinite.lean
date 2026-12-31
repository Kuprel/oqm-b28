import ResetInteger

/-!
# A bounded box of coefficient indices suffices at each finite length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

theorem walk_degree (n k : ℕ) (x : Config n) : (walk n k x).natDegree ≤ k := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    exact natDegree_add_le_of_degree_le ((ih x).trans (Nat.le_succ k))
      (natDegree_sum_le_of_forall_le _ _ fun j _ =>
        advance_degree (ih x) (ih (turn j x)) (x.1 j))

theorem insert_degree {u : Counts n} (hu : ∀ x, (u x).natDegree ≤ k) (x : Config n) :
    (insertMark u x).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  split
  · simp
  exact natDegree_add_le_of_degree_le (hu x) (hu _)

theorem load_degree {u v : Counts n} (hu : ∀ x, (u x).natDegree ≤ k)
    (hv : ∀ x, (v x).natDegree ≤ k) (x : Config n) :
    (load u v x).natDegree ≤ 2*k := by
  unfold load
  rw [two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_sum_le_of_forall_le _ _ fun x _ => hu x) (hv x))

theorem sites_degree {u : Counts n} (hu : ∀ x, (u x).natDegree ≤ k) (x : Config n) :
    (sites u x).natDegree ≤ k := by
  unfold sites
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hu x)

def Box (n k : ℕ) : Prop :=
  let u := walk n k
  ∀ i ≤ 2*k, ∀ j ≤ 2*k,
    common (sites (load u u)) (load u (insertMark u)) i j ≤
      common (load (insertMark u) u) (load (insertMark u) u) i j

theorem box_iff (n k : ℕ) : Box n k ↔ Check n k := by
  constructor
  · intro h i j
    have hw := walk_degree n k
    rcases le_or_gt i (2*k) with hi|hi
    · rcases le_or_gt j (2*k) with hj|hj
      · exact h i hi j hj
      have hz (x : Config n) := coeff_eq_zero_of_natDegree_lt
        ((load_degree hw (insert_degree hw) x).trans_lt hj)
      simp only [common,hz,mul_zero,Finset.sum_const_zero,Nat.zero_le]
    have hz (x : Config n) := coeff_eq_zero_of_natDegree_lt
      ((sites_degree (load_degree hw hw) x).trans_lt hi)
    simp only [common,hz,zero_mul,Finset.sum_const_zero,Nat.zero_le]
  · exact fun h i _ j _ => h i j

theorem single_of_boxes
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hpos : 0 < p)
    (test : ∃ᶠ n in atTop, ∃ᶠ k in atTop, Box n (2*k)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  single_of_checks hp hpos (test.mono fun n hn => hn.mono fun k => (box_iff n (2*k)).mp)

end
end Theory.KitaevPauli.Ring.Reset
