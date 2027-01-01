import TurnTest

/-!
# Adding a site with a different field
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A L B : Matrix ι ι ℝ}

theorem extend (h : Site a A L B) (ha : 0 < a) (ht : 0 < t) :
    Site t (P t 1 A L) (fromBlocks 0 1 1 0) (fromBlocks 0 L L 0) := by
  have u := h.step ha
  have z : P t 1 A L = P a (t/a) A L := by
    simp only [P,one_mul,div_mul_cancel₀ _ ha.ne']
  have b : 0 < (t/a)*a := by positivity
  refine ⟨z.symm ▸ P_symm h (t/a),u.tsym,u.tsq,?_,u.tpos,u.jpos,u.jle,?_,?_⟩
  · have e : t • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - fromBlocks 0 L L 0 =
        fromBlocks (t • 1) (-L) (-L) (t • 1) := by
      rw [← fromBlocks_one, fromBlocks_smul]
      ext (x | x) (y | y) <;> simp
    rw [e, P, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul]
    congr 1 <;> simp only [zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero] <;> module
  · rw [z]
    exact P_neg h b.le
  · rw [z]
    exact P_conn h b
end

def pad (A : Mat n) : Mat (n+1) :=
  (fromBlocks A 0 0 (-A) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

noncomputable def spin : (n : ℕ) → ℕ → Mat n
  | 0, _ => 1
  | n+1, 0 => T (n+1)
  | n+1, i+1 => pad (spin n i)

theorem first (n : ℕ) : spin n 0 = T n := by cases n <;> rfl

def changeField (t r : ℝ) (n i : ℕ) := D t n + r • spin n i

theorem front (t r : ℝ) (n : ℕ) : changeField t r (n+1) 0 = P (t+r) 1 (D t n) (T n) := by
  change P t 1 (D t n) (T n) + r • (fromBlocks 0 1 1 0 :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = _
  rw [P,P,fromBlocks_smul,fromBlocks_add]
  simp [add_smul]

theorem behind (t r : ℝ) (n i : ℕ) :
    changeField t r (n+1) (i+1) = P t 1 (changeField t r n i) (T n) := by
  change P t 1 (D t n) (T n) + r • (fromBlocks (spin n i) 0 0 (-(spin n i)) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = _
  rw [P,P,fromBlocks_smul,fromBlocks_add,changeField]
  congr 1 <;> module

theorem site_change (ht : 0 < t) (hr : 0 ≤ r) (n i : ℕ) :
    ∃ a > 0, Site a (changeField t r n i) (T n) (J n) := by
  induction n generalizing i with
  | zero =>
    refine ⟨t+r,by positivity,?_⟩
    have h : changeField t r 0 i = D (t+r) 0 := by
      simp only [changeField,spin,D,← add_smul]
      congr 1
      ring
    rw [h]
    exact site (by positivity) 0
  | succ n ih =>
    cases i with
    | zero =>
      rw [front]
      exact ⟨t+r,by positivity,extend (site ht n) ht (by positivity)⟩
    | succ i =>
      obtain ⟨a,ha,g⟩ := ih i
      rw [behind]
      exact ⟨t,ht,extend g ha ht⟩

end
end Theory.KitaevCut.OneField
