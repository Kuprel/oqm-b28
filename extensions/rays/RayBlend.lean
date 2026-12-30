import RayCube

/-!
# Positive rational representations with sparse numerators
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

abbrev Terms (m : ℕ) := List (ℕ × Fin m)
abbrev Witness (m : ℕ) := ℕ × Terms m

def blend (r : Fin m → Vec n) (l : Terms m) : Vec n :=
  fun x => l.foldr (fun p t => (p.1 : ℤ) * r p.2 x + t) 0

theorem blend_coefficients (r : Fin m → Vec n) (l : Terms m) :
    ∃ w : Fin m → ℤ, (∀ i, 0 ≤ w i) ∧ blend r l = ∑ i, w i • r i := by
  induction l with
  | nil => exact ⟨0,fun _ => le_rfl, by simp; rfl⟩
  | cons p l ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨fun i => (if p.2 = i then (p.1 : ℤ) else 0) + w i,?_,?_⟩
    · intro i
      exact add_nonneg (by split <;> simp) (hw i)
    · simp only [add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,Fintype.sum_ite_eq,← he]
      rfl

def valid (r : Fin m → Vec n) (v : Vec n) (w : Witness m) : Bool :=
  decide (0 < w.1) && equal (fun i => (w.1 : ℤ) * v i) (blend r w.2)

theorem valid_implies (r : Fin m → Vec n) (v : Vec n) (w : Witness m)
    (h : valid r v w = true) : represents r v := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,equal_true] at h
  obtain ⟨z,hz,hb⟩ := blend_coefficients r w.2
  exact ⟨w.1,by exact_mod_cast h.1,z,hz,h.2.trans hb⟩

def closedTest (r : Fin m → Vec n) (A B : IMat n)
    (L R : Fin m → Witness m) (i : Fin m) : Bool :=
  valid r (action A (r i)) (L i) && valid r (action B (r i)) (R i)

def pairTest (r : Fin m → Vec n) (G : IMat n) (i : Fin m) : Bool :=
  allRows (fun j => decide (0 ≤ inner (r j) (action G (r i))))

theorem certify [NeZero m] (r : Fin m → Vec n) (A B G : IMat n)
    (L R : Fin m → Witness m)
    (hA : A = left n) (hB : B = right n) (hG : G = gap n)
    (h : equal (r 0) (Pi.single (vac n) 1) = true)
    (hl : allRows (closedTest r A B L R) = true)
    (hp : allRows (pairTest r G) = true) : Certificate r where
  start := by
    apply valid_implies _ _ (1,[(1,0)])
    rw [valid,Bool.and_eq_true,equal_true]
    refine ⟨rfl,?_⟩
    ext x
    simp [blend,(equal_true _ _).mp h]
  closed := by
    intro b i
    have hx := (all_true _).mp hl i
    rw [closedTest,Bool.and_eq_true,action_eq,action_eq,hA,hB] at hx
    cases b
    · exact valid_implies _ _ (L i) hx.1
    · exact valid_implies _ _ (R i) hx.2
  pair := by
    intro i j
    have h₁ := (all_true _).mp hp j
    have h₂ := (all_true _).mp h₁ i
    rwa [decide_eq_true_eq,inner_eq,action_eq,hG] at h₂

end
end Theory.KitaevCut.Products.Rays
