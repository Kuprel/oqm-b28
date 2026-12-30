import SlopeInterval
import SlopeRows

/-!
# Integer hypotheses for an interval test

The witnesses can be computed by any method. The integer rows alone
suffice to validate the inequalities, including an interval beyond the
last starting point. The ring has n + 3 sites.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Slope
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Green
open scoped Fin.CommRing ComplexOrder MatrixOrder
noncomputable section

variable {n : ℕ} {a b c lo hi : ℤ}

def point (p : ℤ) : ℝ := (p:ℝ)/4000
def limit (q : ℤ) : ℝ := (q:ℝ)/4000000000
abbrev Weights (n : ℕ) := Index n → ℤ

def iterm (p : ℤ) (v : Weights n) (x : Index n) (j : Fin (n+3)) : ℤ :=
  (if x j = 0 then 4*(4000+p) else 0) * v x -
    (2*p + if x j = 0 then 16000 else 0) * v (pairFlip (j+1) x)

def irow (p : ℤ) (v : Weights n) (x : Index n) : ℤ :=
  1000000 * ∑ j, iterm p v x j

def realVec (v : Weights n) : Vec n := fun x => ↑(v x)

theorem cast_row (p : ℤ) (v : Weights n) (x : Index n) :
    (irow p v x : ℝ) = 4000000000 * row (point p) (realVec v) x := by
  simp only [irow, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [iterm, term, realVec, point]
  split_ifs <;> push_cast <;> ring

/-- Enclosure for one mesh point. The lower and upper bounds are
    expressed in units of 1/(4000 · 1000000). -/
def Enclosed (n : ℕ) (p lo hi : ℤ) : Prop :=
  ∃ v : Weights n, ∀ x, negative x → 0 < v x ∧
    lo * v x ≤ irow p v x ∧ irow p v x ≤ hi * v x

theorem Enclosed.cost_mem (hb : 0 < b) (h : Enclosed n b lo hi) :
    cost n (point b) ∈ Icc (limit lo) (limit hi) := by
  obtain ⟨v,hv⟩ := h
  apply test (v := realVec v) (by unfold point; positivity)
  · exact fun x hx => by unfold realVec; exact_mod_cast (hv x hx).1
  · intro x hx
    have hl : (lo:ℝ) * (v x:ℝ) ≤ (irow b v x:ℝ) := by exact_mod_cast (hv x hx).2.1
    rw [cast_row] at hl
    rw [limit, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ 4000000000]
    exact hl
  · intro x hx
    have hh : (irow b v x:ℝ) ≤ (hi:ℝ) * (v x:ℝ) := by exact_mod_cast (hv x hx).2.2
    rw [cast_row] at hh
    rw [limit, div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm _ 4000000000]
    exact hh

def gap (n : ℕ) (a b c hi lo : ℤ) :=
  4000*(lo-hi) + 2*a*((n:ℤ)+3)*(c-b)*1000000

theorem gap_pos (h : 0 < gap n a b c hi lo) :
    0 < limit lo - limit hi + 2 * count n * point a * (point c - point b) := by
  have hh : (0:ℝ) < (gap n a b c hi lo:ℝ) := by exact_mod_cast h
  unfold gap at hh
  push_cast at hh
  unfold limit point count
  linear_combination hh / 16000000000000

theorem point_lt (h : a < b) : point a < point b := by
  unfold point
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

structure Cell (n : ℕ) (a b : ℤ) : Prop where
  positive : 0 < a
  ordered : a < b
  checked : ∃ c l h L H : ℤ, b < c ∧ Enclosed n b l h ∧ Enclosed n c L H ∧ 0 < gap n a b c h L

theorem Cell.increase (h : Cell n a b) :
    StrictMonoOn (value n) (Icc (point a) (point b)) := by
  obtain ⟨c,l,k,L,K,bc,hb,hc,g⟩ := h.checked
  have ha : 0 < point a := by have := h.positive; unfold point; positivity
  have bpos := h.positive.trans h.ordered
  intro x hx y hy hxy
  exact secant ha hxy hx.1 hy.2 (point_lt bc) (hb.cost_mem bpos).2
    (hc.cost_mem (bpos.trans bc)).1 (gap_pos g)

inductive Cover (n : ℕ) : ℤ → ℤ → Prop
  | one {a b : ℤ} (h : Cell n a b) : Cover n a b
  | append {a b c : ℤ} (h : Cover n a b) (k : Cell n b c) : Cover n a c

theorem Cover.result (h : Cover n a b) :
    point a < point b ∧ StrictMonoOn (value n) (Icc (point a) (point b)) := by
  induction h with
  | one h => exact ⟨point_lt h.ordered, h.increase⟩
  | append _ k ih =>
    have e := point_lt k.ordered
    exact ⟨ih.1.trans e, join ih.1.le e.le ih.2 k.increase⟩

theorem interval (h : ∃ d ≥ (696 : ℤ), Cover n 516 d) :
    StrictMonoOn (value n) (Icc (129/1000 : ℝ) (174/1000)) := by
  obtain ⟨d,hd,h⟩ := h
  apply h.result.2.mono
  apply Icc_subset_Icc
  · norm_num [point]
  · have hh : (696:ℝ) ≤ d := by exact_mod_cast hd
    unfold point
    linarith

end
end Theory.KitaevPauli.Ring.Slope
