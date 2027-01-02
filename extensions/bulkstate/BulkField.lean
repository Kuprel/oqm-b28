import BulkWard

/-! A minimizing state at one coupling gives a trial state at every coupling. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
def pair (α : ℝ) :=
  mean α (front σz (1 : Register 1)) + mean α (pairL 0)

def triple (α : ℝ) := mean α (tripleL 0)

def field (α : ℝ) := 1-α + α * pair α

theorem z_const (α : ℝ) (n : ℕ) :
    mean α (front σz (1 : Register (n+1))) = mean α (front σz (1 : Register 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := mean_back α (front σz (1 : Register (n+1)))
    rw [← front_back,back_one] at h
    exact h.trans ih

theorem pair_const (α : ℝ) (n : ℕ) : mean α (pairL n) = mean α (pairL 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair_left,mean_back,ih]

theorem triple_const (α : ℝ) (n : ℕ) : mean α (tripleL n) = triple α := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triple_left,mean_back,ih]

theorem formula (α β : ℝ) (n : ℕ) :
    mean α (band n β) = (1-β)^2 + β^2 +
      2*β*(1-β)*pair α + 2*β^2*triple α := by
  simp only [band,map_add,map_smul,smul_eq_mul,mean_one,mul_one,z_const α (n+1),
    pair_const α (n+1),triple_const,pair]

theorem base (α β : ℝ) :
    mean α (lineSq 1 β) = β^2 + 2*(1-β)*(1-β + β*pair α) := by
  simp only [square_two,map_add,map_smul,smul_eq_mul,mean_one,mul_one,pair]
  ring

theorem open_trial (n : ℕ) (α β : ℝ) :
    mean α (lineSq (n+1) β) = mean α (lineSq 1 β) + n * mean α (band 0 β) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,map_add,mean_front,formula α β n,ih,formula α β 0,Nat.cast_succ]
    ring

theorem nonnegative (α β : ℝ) : 0 ≤ mean α (band 0 β) := by
  by_contra! p
  obtain ⟨n,hn⟩ := exists_nat_gt (mean α (lineSq 1 β) / (-mean α (band 0 β)))
  rw [div_lt_iff₀ (neg_pos.mpr p)] at hn
  have b : 0 ≤ mean α (lineSq (n+1) β) :=
    (law α _).positive (square_nonneg (block_herm _ _))
  rw [open_trial] at b
  linarith

theorem minimizes (α : ℝ) {β : ℝ} (hb : β ∈ Icc (0:ℝ) (1/2)) :
    2*densityE β ≤ mean α (band 0 β) := by
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt
    ((mean α (lineSq 1 β) + β^2) / (2*densityE β - mean α (band 0 β)))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hm
  have c := (cut_bounds hb (by omega : m+1+1 ≠ 0)).2
  have b : mean α ((2*cutE β (m+1+1)) • (1 : Register (m+1+1))) ≤
      mean α (lineSq (m+1) β) := mean_mono α (block_floor (m+1) β)
  rw [map_smul,smul_eq_mul,mean_one,open_trial] at b
  push_cast at b c
  linarith only [hm,b,c,density_nonneg hb]

theorem scaled (ha : α ∈ Icc (0:ℝ) (1/2)) {r : ℝ} (hr : 1+r ≠ 0) :
    (1+r)^2 * mean α (band 0 (α/(1+r))) =
      2*densityE α + 2*r*field α + r^2 := by
  rw [← interaction 0 ha,formula,formula,field]
  field_simp
  ring

theorem bound (ha : α ∈ Icc (0:ℝ) (1/2)) : field α ^ 2 ≤ 2*densityE α := by
  let S := {r : ℝ | 0 ≤ 2*densityE α + 2*r*field α + r^2}
  have hs : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have h : ({-1}ᶜ : Set ℝ) ⊆ S := by
    intro r hr
    change r ≠ -1 at hr
    change 0 ≤ 2*densityE α + 2*r*field α + r^2
    rw [← scaled ha (by intro e; apply hr; linarith : 1+r ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (nonnegative _ _)
  have u := closure_minimal h hs
  rw [closure_compl_singleton] at u
  have k : 0 ≤ 2*densityE α + 2*(-field α)*field α + (-field α)^2 := u (mem_univ _)
  linarith

theorem field_bound (ha : α ∈ Icc (0:ℝ) (1/2)) : |field α| ≤ Real.sqrt (2*densityE α) :=
  Real.abs_le_sqrt (bound ha)

end
end Theory.KitaevBlock.Bulk
