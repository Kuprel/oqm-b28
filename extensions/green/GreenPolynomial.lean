import GreenOrder

/-!
# A coefficient test for the Green matrix

Write a matrix entry as p/q in the variable x = 1/α - 2. The coefficient
test on p q' - p' q involves only polynomials. It avoids subdivision
of the parameter interval, including near x = 0.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Green
open Matrix ManyBitPauli KitaevLimit Set Polynomial
open scoped Fin.CommRing
noncomputable section

variable {n : ℕ} {α β p : ℝ}

def Nonnegative (f : ℝ[X]) : Prop := ∀ k, 0 ≤ f.coeff k

theorem Nonnegative.value {f : ℝ[X]} (h : Nonnegative f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f.eval x := by
  rw [eval_eq_sum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (h k) (pow_nonneg hx _)

def test (f q : ℝ[X]) := f * derivative q - derivative f * q

theorem quotient {f q : ℝ[X]} (hg : ∀ x : ℝ, 0 < x → q.eval x ≠ 0)
    (ht : Nonnegative (test f q)) :
    AntitoneOn (fun x => f.eval x / q.eval x) (Ioi (0:ℝ)) := by
  have h (x : ℝ) (hx : 0 < x) := (f.hasDerivAt x).div (q.hasDerivAt x) (hg x hx)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hp : 0 < x := interior_subset hx
  have h' := ht.value hp.le
  rw [test,eval_sub,eval_mul,eval_mul] at h'
  change deriv ((fun y => f.eval y) / (fun y => q.eval y)) x ≤ 0
  rw [(h x hp).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

def variableAt (α : ℝ) := 1/α - 2

theorem variable_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) : 0 < variableAt α := by
  rw [variableAt,sub_pos,lt_div_iff₀ ha.1]
  linarith [ha.2]

structure Presentation (n : ℕ) where
  source : Mat n
  top : Index n → Index n → ℝ[X]
  bottom : ℝ[X]
  regular : ∀ t : ℝ, 0 < t → bottom.eval t ≠ 0

def Presentation.entry (r : Presentation n) (α : ℝ) : Mat n :=
  Matrix.of (fun i j => (r.top i j).eval (variableAt α) / r.bottom.eval (variableAt α))

structure Presentation.Valid (r : Presentation n) : Prop where
  good : Source r.source
  inverse : ∀ α ∈ Ioo (0:ℝ) (1/2), Resolvent α r.source (r.entry α)
  signs : ∀ i j, negative i → negative j → Nonnegative (test (r.top i j) r.bottom)

theorem Presentation.Valid.order {r : Presentation n} (h : r.Valid)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) :
    Dominates (r.entry α) (r.entry β) 1 := by
  intro i j hi hj
  rw [one_mul]
  exact quotient r.regular (h.signs i j hi hj) (variable_pos hb) (variable_pos ha)
    (show variableAt β ≤ variableAt α from sub_le_sub (one_div_lt_one_div_of_lt ha.1 hlt).le le_rfl)

theorem Presentation.Valid.energy {r : Presentation n} (h : r.Valid)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) :
    scaled β n ≤ scaled α n := by
  simpa only [one_mul] using finite ha hb h.good (h.inverse α ha) (h.inverse β hb) (h.order ha hb hlt)

def Certificates : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∃ r : Presentation n, r.Valid

theorem Certificates.along (h : Certificates) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) : Along α β 1 := by
  intro m
  obtain ⟨n,hn,r,hr⟩ := h m
  exact ⟨n,hn,_,_,_,hr.good,hr.inverse α ha,hr.inverse β hb,hr.order ha hb hlt⟩

theorem Certificates.density (h : Certificates) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) :
    α^2 * densityE β ≤ β^2 * densityE α := by
  simpa only [one_mul] using (h.along ha hb hlt).density zero_le_one ha hb

theorem Certificates.interval (h : Certificates)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hpos : 0 < p) {β : ℝ} (hb : β ∈ Icc p (1/2:ℝ)) : densityE β = 0 := by
  apply Green.interval _ hp hpos hb
  intro a b ha hlt hb
  exact ⟨1,zero_le_one,h.along ⟨ha,hlt.trans hb⟩ ⟨ha.trans hlt,hb⟩ hlt⟩

end
end Theory.KitaevPauli.Ring.Green
