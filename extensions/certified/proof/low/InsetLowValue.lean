import InsetLowCheck

/-!
# Reading the rational matrices without loss of precision
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Low
open Metal Board Matrix KitaevCheck
noncomputable section
variable {f : Low} {s : Shell.Side} {z : Shell.Rect} {n : ℕ} {u : Storage} {c : Relay}

theorem Checked.atRow (h : f.Checked s z n u c) (i : ℕ) (hi : i < n) :
    (((((clipped n (2^230) f.Y i = true ∧ clipped 1 (2^225) f.b i = true) ∧
    checkRaw n radius (c.A false) i = true) ∧ checkRaw n radius (c.A true) i = true) ∧
    (slab 1 f.b).cell i 0 = s.seed i * (scale:ℤ)) ∧
    (u.root n).cell i 0 = (slab 1 f.b).cell i 0) ∧
    ∀ j < n, (trans s n u c false i j = true ∧ trans s n u c true i j = true) ∧
    f.value s z n u i j = true := by
  have hh := h.rows i hi
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,every_eq] at hh
  exact hh.1

theorem total_eq (s : Shell.Side) (j n : ℕ) :
    total s j n = ∑ i ∈ Finset.range n, |s.weight i j| := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total,ih,Finset.sum_range_succ]

theorem Checked.column (h : f.Checked s z n u c) (j : Fin n) :
    (∑ i : Fin n, |s.weighted n i j|) ≤ (128:ℝ) := by
  have hh := h.rows _ j.isLt
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hc := hh.2
  rw [total_eq] at hc
  have hd : (∑ i ∈ Finset.range n, |(s.weight i j:ℝ)|) ≤ 128*2^80 := by
    exact_mod_cast hc
  simp only [Shell.Side.weighted,of_apply,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^80)]
  rw [← Finset.sum_div,div_le_iff₀ (by positivity)]
  rw [← Fin.sum_univ_eq_sum_range] at hd
  exact hd

theorem Checked.atCell (h : f.Checked s z n u c) (d : Bool) (i j : Fin n) :
    accurate (s.trans d i j) s.unit ((slab n (c.A d)).cell i j) = true ∧
    (u.root n).cell i (1 + (if d then 1 else 0)*n+j) = (slab n (c.A d)).cell i j := by
  have hh := ((h.atRow _ i.isLt).2 _ j.isLt).1
  simp only [trans,Bool.and_eq_true,decide_eq_true_eq] at hh
  cases d; exact hh.1; exact hh.2

theorem Checked.trans (h : f.Checked s z n u c) (d : Bool) :
    Near (Frame.ord n) (Frame.ord n) (slab n (c.A d)) scale
      ((s.basis n).trans d) (1/2^223) := by
  refine ⟨fit_slab (fun i hi => ?_),scale_pos,?_⟩
  · have ha := (h.atRow i hi).1.1.1
    cases d; exact ha.1.2; exact ha.2
  intro i j
  exact accurate.real h.unit (h.atCell d i j).1

theorem Checked.weight (h : f.Checked s z n u c) :
    Near (Frame.ord n) (Frame.ord n) (slab n f.Y) scale (s.weighted n) 0 := by
  refine ⟨clipped_fit (fun _ hi => (h.atRow _ hi).1.1.1.1.1.1),scale_pos,?_⟩
  intro i j
  have hh := ((h.atRow _ i.isLt).2 _ j.isLt).2
  simp only [value,Bool.and_eq_true,decide_eq_true_eq] at hh
  simp only [Matrix.sub_apply,Shell.Side.weighted,Board.mat,of_apply,Frame.ord,hh.1]
  apply le_of_eq
  rw [abs_eq_zero]
  push_cast
  unfold scale
  norm_num
  ring

theorem Checked.seed (h : f.Checked s z n u c) :
    Near (Frame.ord n) Frame.single (slab 1 f.b) scale (s.basis n).initial 0 := by
  refine ⟨clipped_fit (fun _ hi => (h.atRow _ hi).1.1.1.1.1.2),scale_pos,?_⟩
  intro i j
  have hh := (h.atRow _ i.isLt).1.1.2
  simp only [Matrix.sub_apply,Shell.Side.basis,Board.mat,of_apply,Frame.ord,Frame.single,hh]
  norm_num [scale]

theorem Checked.cost (h : f.Checked s z n u c) (hu : u.Checked n) :
    Near (Frame.ord n) (Frame.ord n) (u.cost n) scale
      (s.weighted n + (withZ s z).weighted n) 0 := by
  refine ⟨hu.fk,scale_pos,?_⟩
  intro i j
  have hh := ((h.atRow _ i.isLt).2 _ j.isLt).2
  simp only [value,Bool.and_eq_true,decide_eq_true_eq] at hh
  simp only [Matrix.sub_apply,Matrix.add_apply,Shell.Side.weighted,Board.mat,
    of_apply,Frame.ord,withZ,hh.2]
  apply le_of_eq
  rw [abs_eq_zero]
  norm_num [scale]
  ring

end
end Theory.KitaevCut.Inset.Machine.Iron.Low
