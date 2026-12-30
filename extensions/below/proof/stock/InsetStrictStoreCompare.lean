import InsetStrictStoreCoordinate
import InsetStrictStorePerturb

/-!
# Accuracy of the rounded realization
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Matrix Guard
noncomputable section

variable {d : Source} {n : ℕ} {V : Proposal}

theorem Ready.close (hr : Ready d n) (h : Accepted d.s n V)
    (hz : StrictRun.Checked d.s n d.t) (hn : n ≤ 2^13) :
    Close (values h.basis (actual h eps)) (trial d n) where
  a i := by
    change |StrictRun.position h (actual h eps).a i - _| ≤ _
    rw [StrictRun.start]
    exact trial_a hz i
  b i := by
    change (actual h eps).b (h.basis i) = _
    rw [StrictRun.basis_output,trial_b]
  p := StrictRun.close_row h hz
  q := StrictRun.close_col h hz
  u := hr.output h
  v := hr.col h hz hn
  w := hr.row h hz hn
  T b i j := congrFun (input_step h i b) j
  head i := by
    change |StrictRun.position h (actual h eps).a i| ≤ _
    rw [StrictRun.start]
    exact StrictRun.head_bound hz i
  endVec i := by
    change |(actual h eps).b (h.basis i)| ≤ _
    rw [StrictRun.basis_output]
    exact (hz.vector i).2.2.2
  control i := (hz.vector i).2.1

theorem rounded_edge (h : Ready d n) (b : Bool) (i j : Site n) :
    |1.0125*edge (trial d n) eps b i j - letter d b (number i) (number j)| ≤ 1/2^160 := by
  rw [h.read,letter]
  simp only [sector,t,StrictStorage.row,m,addr_number]
  split
  · exact floor_move d i j
  · norm_num

theorem Ready.accurate (hr : Ready d n) (h : Accepted d.s n V)
    (hz : StrictRun.Checked d.s n d.t) (hn : n ≤ 2^13) :
    Accurate d n (actual h eps) eps (axes h.basis) := by
  have hh := hr.close h hz hn
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨k,rfl⟩ := cover i
    rw [start_eq eps h.basis (actual h eps) (h.seed eps (left h eps) (right h eps) (by rw [hz.mass];exact hz.pos)).normalized,
      beginAt,g,addr_number]
    exact (abs_sub_le _ _ _).trans ((add_le_add (hh.front k) (floor_first d k)).trans
      (by norm_num))
  · intro i
    obtain ⟨k,rfl⟩ := cover i
    rw [final_eq,endAt,f,addr_number]
    exact (abs_sub_le _ _ _).trans ((add_le_add (hh.last k) (floor_last d k)).trans
      (by norm_num))
  · intro b i j
    obtain ⟨k,rfl⟩ := cover i
    obtain ⟨l,rfl⟩ := cover j
    rw [advance_eq]
    exact (abs_sub_le _ _ _).trans ((add_le_add (hh.step b k l) (rounded_edge hr b k l)).trans
      (by norm_num))

theorem test (hr : Ready d n) (h : Accepted d.s n V) (hz : StrictRun.Checked d.s n d.t)
    {c : Table} {X : Rows} (hx : RowsValid d n c X) (en : energyTest d n X = true) :
    (actual h eps).Test eps 1.0125 5.938e-9 := by
  have hn : n ≤ 2^13 := by have := hx.dim; omega
  exact verified hx en (hr.accurate h hz hn) (h.ends _) (h.seed eps _ _ (by rw [hz.mass]; exact hz.pos)).contract

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
