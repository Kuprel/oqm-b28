import GreenRatio

/-!
# The adjacent coefficient test for a common source

The source may be the identity or projection onto functions constant on
rotation orbits. The numerator need only satisfy a polynomial identity
on odd vectors. The signs are checked on odd entries.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Green
open Matrix ManyBitPauli KitaevLimit Set Single
open scoped Fin.CommRing
noncomputable section

variable {n : ℕ} {α β p : ℝ}

def arg (n : ℕ) (α : ℝ) : ℝ := ((n:ℝ)+3)/2 * variableAt α

theorem arg_pos (n : ℕ) (h : α ∈ Ioo (0:ℝ) (1/2)) : 0 < arg n α :=
  mul_pos (by positivity) (variable_pos h)

theorem arg_le (n : ℕ) (ha : 0 < α) (h : α < β) : arg n β ≤ arg n α :=
  mul_le_mul_of_nonneg_left (sub_le_sub (one_div_lt_one_div_of_lt ha h).le le_rfl)
    (by positivity)

structure Data (n : ℕ) where
  source : Mat n
  degree : ℕ
  a : Index n → Index n → ℕ → ℝ
  b : ℕ → ℝ

def Data.num (r : Data n) (α : ℝ) : Mat n :=
  Matrix.of fun i j => poly r.degree (r.a i j) (arg n α)

def Data.den (r : Data n) (α : ℝ) : ℝ := poly r.degree r.b (arg n α)

def Data.green (r : Data n) (α : ℝ) : Mat n := (r.den α)⁻¹ • r.num α

structure Data.Valid (r : Data n) : Prop where
  source : Source r.source
  symmetric : ∀ i j, r.a i j = r.a j i
  equation : ∀ α ∈ Ioo (0:ℝ) (1/2), ∀ w : Vec n, Supported w →
    r.num α *ᵥ (op α n *ᵥ w) = r.den α • (r.source *ᵥ w)
  ratios : ∀ i j, negative i → negative j → Ratio r.degree (r.a i j) r.b

variable {r : Data n}

theorem Data.Valid.positive (h : r.Valid) (ha : α ∈ Ioo (0:ℝ) (1/2)) : 0 < r.den α :=
  (h.ratios _ _ (ref_neg n) (ref_neg n)).den.value (arg_pos n ha)

theorem Data.Valid.inverse (h : r.Valid) (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    Resolvent α r.source (r.green α) := by
  constructor
  · ext i j
    simp only [Data.green, transpose_apply, Matrix.smul_apply, Data.num, of_apply,
      h.symmetric j i]
  · intro w hw
    rw [Data.green, smul_mulVec, h.equation _ ha _ hw, inv_smul_smul₀ (h.positive ha).ne']

theorem Data.Valid.order (h : r.Valid) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) :
    Dominates (r.green α) (r.green β) 1 := by
  intro i j hi hj
  simp only [Data.green, Matrix.smul_apply, Data.num, of_apply, Data.den,
    smul_eq_mul, one_mul, ← div_eq_inv_mul]
  exact (h.ratios _ _ hi hj).order (arg_pos _ hb) (arg_le _ ha.1 hlt)

theorem Data.Valid.energy (h : r.Valid) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) : scaled β n ≤ scaled α n := by
  simpa only [one_mul] using finite ha hb h.source (h.inverse ha) (h.inverse hb) (h.order ha hb hlt)

def Unbounded : Prop := ∀ m : ℕ, ∃ n ≥ m, ∃ r : Data n, r.Valid

theorem Unbounded.along (h : Unbounded) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) : Along α β 1 := by
  intro m
  obtain ⟨n,hn,r,hr⟩ := h m
  exact ⟨n,hn,_,_,_,hr.source,hr.inverse ha,hr.inverse hb,hr.order ha hb hlt⟩

theorem Unbounded.density (h : Unbounded) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hlt : α < β) :
    α^2 * densityE β ≤ β^2 * densityE α := by
  simpa only [one_mul] using (h.along ha hb hlt).density zero_le_one ha hb

theorem Unbounded.interval (h : Unbounded)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hpos : 0 < p) {β : ℝ} (hb : β ∈ Icc p (1/2:ℝ)) : densityE β = 0 := by
  apply Green.interval _ hp hpos hb
  intro a b ha hlt hb
  exact ⟨1,zero_le_one,h.along ⟨ha,hlt.trans hb⟩ ⟨ha.trans hlt,hb⟩ hlt⟩

end
end Theory.KitaevPauli.Ring.Green
