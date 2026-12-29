import CreditNoise
import Kitaev.Cut.RawN

/-! Four patterns immediately before a run determine the diagonal correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Cert
open Finset Block Window
noncomputable section

section
variable {d h wt s w su T : ℕ} {Rc Lc Uc : Code} (t : Ten d (h+1) wt s w su T Rc Lc Uc)
variable {f0 : ℕ} (hp : FamPos d f0 (h+1) wt s w su Rc Uc)

/- Any diagonal entry on an indicator word gives a lower bound after lifting. -/
include hp in
theorem diag_entry {k u sN : ℕ} {gd : ℤ} {N : Code} (h0 : (0:ℝ) < gd)
    (pN : ∀ α < 4*d, ∀ β < 4*d, 0 ≤ iM u sN N α β ∧ (iM u sN N α β ≠ 0 → f0 ≤ α%(2*d)/2 ∧ f0 ≤ β%(2*d)/2))
    {x : ℕ} (hx : x < 2^(h+1+k+2)) {a : ℕ} (ha : a < d) (fa : f0 ≤ a)
    (v : hit d f0 (h+1) wt s w su T Rc Uc k a (x/2%2^(h+1+k)) = true) :
    let α := x%2*(2*d)+(2*a+x/2/2^(h+1+k))
    (iM u sN N α α : ℝ)/gd ≤ (fam t).LV (fun α β => (iM u sN N α β : ℝ)/gd) k x x := by
  let y := x
  have hy : y < 2^(h+1+k+2) := hx
  have hd : 0 < d := by omega
  -- every summand is nonnegative
  have ix : ∀ x, x < 2^(h+1+k+2) → ∀ i < d, x%2*(2*d)+(2*i+x/2/2^(h+1+k)) < 4*d ∧ (x%2*(2*d)+(2*i+x/2/2^(h+1+k)))%(2*d)/2 = i := by
    intro x hx i hi
    have tx := (Fam.parts hx).1
    generalize x/2/2^(h+1+k) = X at *
    have l1 : 2*i+X < 2*d := by omega
    refine ⟨?_, by rw [mdl l1]; omega⟩
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with s | s <;> rw [s] <;> omega
  have pos : ∀ i ∈ range d, ∀ j ∈ range d, 0 ≤ (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd *
      ((fam t).V k i (x/2%2^(h+1+k)) * (fam t).V k j (y/2%2^(h+1+k))) := by
    intro i hi j hj
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    obtain ⟨a1, a2⟩ := ix x hx i hi
    obtain ⟨b1, b2⟩ := ix y hy j hj
    obtain ⟨p1, p2⟩ := pN _ a1 _ b1
    by_cases c : iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) = 0
    · rw [c]; simp
    · have q := p2 c
      rw [a2, b2] at q
      exact mul_nonneg (div_nonneg (by exact_mod_cast p1) h0.le)
        (mul_nonneg (V_nonneg t hp k i hi q.1 _ (Nat.mod_lt _ (by positivity))) (V_nonneg t hp k j hj q.2 _ (Nat.mod_lt _ (by positivity))))
  have LV0 : 0 ≤ (fam t).LV (fun α β => (iM u sN N α β : ℝ)/gd) k x y := sum_nonneg fun i hi => sum_nonneg fun j hj => pos i hi j hj
  have LV1 : ∀ i < d, ∀ j < d, f0 ≤ i → f0 ≤ j → hit d f0 (h+1) wt s w su T Rc Uc k i (x/2%2^(h+1+k)) = true →
      hit d f0 (h+1) wt s w su T Rc Uc k j (y/2%2^(h+1+k)) = true →
      (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd ≤ (fam t).LV (fun α β => (iM u sN N α β : ℝ)/gd) k x y := by
    intro i hi j hj fi fj vi vj
    have v1 := V_hit t hp k i hi fi _ (Nat.mod_lt _ (by positivity)) vi
    have v2 := V_hit t hp k j hj fj _ (Nat.mod_lt _ (by positivity)) vj
    have n0 : (0:ℝ) ≤ (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd :=
      div_nonneg (by exact_mod_cast (pN _ (ix x hx i hi).1 _ (ix y hy j hj).1).1) h0.le
    refine le_trans (le_mul_of_one_le_right n0 (one_le_mul_of_one_le_of_one_le v1 v2)) ?_
    exact le_trans (single_le_sum (f := fun j => (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd *
        ((fam t).V k i (x/2%2^(h+1+k)) * (fam t).V k j (y/2%2^(h+1+k)))) (fun j hj => pos i (mem_range.2 hi) j hj) (mem_range.2 hj))
      (single_le_sum (f := fun i => ∑ j ∈ range d, (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd *
        ((fam t).V k i (x/2%2^(h+1+k)) * (fam t).V k j (y/2%2^(h+1+k)))) (fun i hi => sum_nonneg fun j hj => pos i hi j hj) (mem_range.2 hi))
  exact LV1 a ha a ha fa fa v v
end

namespace RawN
variable {r : RawN}

/-- Test both choices for the last bit of the word. -/
def Includes (r : RawN) : Prop :=
  ∀ v < 4, ∀ q < 2,
    hit 21 12 5 256 17 320 81 16 r.Rc r.Uc 8 (12+v/2) (v/2) = true ∧
    let i := v%2*42 + (2*(12+v/2)+q)
    iM 14 13 r.N i i = 5*(r.D : ℤ) - (if v.testBit 1 then 4*((r.D:ℤ)+r.u) else 0)
      - (if v.testBit 0 then 4*(r.u:ℤ) else 0)

theorem strong (G : r.Good) (B : r.Includes) :
    ∀ x < 2^(12+3), ∀ y < 2^(12+3),
      touch (1+r.ε) 12 x y + surcharge r.ε 12 x y ≤ (small G).cert.T x y := by
  intro x hx y hy
  have base := (small G).cert.tch x hx y hy
  by_cases eq : x = y
  · subst y
    have dead : touch (1+r.ε) 12 x x = 0 := by simp [touch]
    rw [dead, zero_add, surcharge, ite_eq_left rfl, full]
    by_cases c : x/4%2^12 = 0
    · rw [ite_eq_left c, mul_one]
      set v := x%4
      set q := x/2/2^13
      have hv : v < 4 := Nat.mod_lt _ (by decide)
      have hq : q < 2 := by unfold q; omega
      have a : x/2%2^13 = v/2 := by unfold v; omega
      have a0 : x%2 = v%2 := by unfold v; omega
      have b0 : x.testBit 0 = v.testBit 0 := by
        exact (Nat.testBit_mod_two_pow x 2 0).symm
      have b1 : x.testBit 1 = v.testBit 1 := by
        exact (Nat.testBit_mod_two_pow x 2 1).symm
      have gd : 0 < (r.D:ℝ) := by exact_mod_cast G.D0
      obtain ⟨hit0, val⟩ := B v hv q hq
      have g := diag_entry G.ten G.fp (k := 8) (gd := r.gd) (by rw [gd_eq]; exact gd)
        G.pN hx (a := 12+v/2) (by omega) (by omega) (by rw [a]; exact hit0)
      refine le_trans ?_ g
      rw [a0, val, gd_eq]
      simp only [credit, Window.sl, sgnb, Nat.reduceSub, Nat.reduceEqDiff, ite_false, b0, b1, ε]
      split_ifs <;> push_cast <;> field_simp <;> linarith
    · rw [ite_eq_right c, mul_zero]
      simpa only [dead] using base
  · simpa [surcharge, eq] using base
end RawN
end
end Theory.KitaevCut.Cert
