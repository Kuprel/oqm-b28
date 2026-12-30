import WalkPencil

/-!
# An integer polynomial of degree at most twice the step count
-/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

open InverseMoment

abbrev PV (n : ℕ) := Cube n → Polynomial ℤ

def origin (n : ℕ) : PV n := Pi.single (vac n) 1

def form (n m : ℕ) : Polynomial ℤ :=
  ((shift n)^m *ᵥ (delta n *ᵥ origin n)) ⬝ᵥ
    (delta n *ᵥ ((shift n)^m *ᵥ origin n))

theorem eval_origin (t : ℝ) (n : ℕ) : evaluate t ∘ origin n = blank n := by
  funext i
  by_cases h : i = vac n <;> simp [origin,blank,h]

theorem eval_action (t : ℝ) (A : PMat n) (v : PV n) :
    evaluate t ∘ (A *ᵥ v) = ((evaluate t).mapMatrix A) *ᵥ (evaluate t ∘ v) :=
  funext ((evaluate t).map_mulVec A v)

theorem eval_form (t : ℝ) (n m : ℕ) : evaluate t (form n m) = Walk.pair t n m := by
  rw [form,RingHom.map_dotProduct]
  simp only [eval_action,map_pow,eval_shift,eval_delta,eval_origin,Walk.pair,run]

def Bound (v : PV n) (k : ℕ) : Prop := ∀ i, (v i).natDegree ≤ k

def Order (A : PMat n) (k : ℕ) : Prop := ∀ i j, (A i j).natDegree ≤ k

theorem dot_bound {v w : PV n} (hv : Bound v m) (hw : Bound w k) :
    (v ⬝ᵥ w).natDegree ≤ m+k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun i _ => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hv i) (hw i))

theorem action_bound {A : PMat n} {v : PV n} (ha : Order A m) (hv : Bound v k) :
    Bound (A *ᵥ v) (m+k) :=
  fun i => dot_bound (ha i) hv

theorem degree_origin (n : ℕ) : Bound (origin n) 0 := by
  intro i
  by_cases h : i = vac n <;> simp [origin,h]

theorem order_sub (A : PMat n) : Order (atInt 1 A - atInt 0 A) 0 := by
  intro i j
  simp only [atInt, Matrix.sub_apply,Matrix.map_apply,← Polynomial.C_sub,Polynomial.natDegree_C,le_refl]

theorem order_delta (n : ℕ) : Order (delta n) 0 := order_sub _

theorem order_shift (n : ℕ) : Order (shift n) 1 := by
  intro i j
  rw [shift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp [atInt]
  · exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (le_of_eq Polynomial.natDegree_X) (order_sub _ i j))

theorem iter_bound {v : PV n} (hv : Bound v 0) (m : ℕ) :
    Bound ((shift n)^m *ᵥ v) m := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,Nat.add_comm m 1]
    exact action_bound (order_shift n) ih

theorem degree (n m : ℕ) : (form n m).natDegree ≤ 2*m := by
  rw [two_mul]
  have h := degree_origin n
  refine dot_bound (iter_bound (action_bound (order_delta n) h) m) ?_
  simpa only [zero_add] using action_bound (order_delta n) (iter_bound h m)

end
end Theory.KitaevCut.Walk
