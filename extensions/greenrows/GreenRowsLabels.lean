import GreenRowsWalk

/-!
# Exact rows for any partition with consistent transitions
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenRows
open Survival UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Config n → ι} {Z V : Matrix ι ι ℝ}

def mark (label : Config n → ι) : Matrix (Config n) ι ℝ :=
  Matrix.of fun x i => if label x = i then 1 else 0

structure Rows (label : Config n → ι) (Z V : Matrix ι ι ℝ) : Prop where
  onto : Function.Surjective label
  z : ∀ x i, Z (label x) i =
    ∑ j, count n * occ (x.1 j) * (mark label x i - mark label (turn j x) i)
  v : ∀ x i, V (label x) i =
    ∑ j, (2*occ (x.1 j)*mark label x i - mark label (turn j x) i)

theorem mark_apply (label : Config n → ι) (M : Matrix ι ι ℝ) (x : Config n) (i : ι) :
    (mark label * M) x i = M (label x) i := by
  simp [Matrix.mul_apply,mark,ite_mul]

theorem Rows.intertwine (h : Rows label Z V) (s : ℝ) :
    op n s * mark label = mark label * pencil Z V (count n*s) := by
  ext x i
  rw [mark_apply,pencil,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,h.z,h.v]
  change (op n s *ᵥ (fun y => mark label y i)) x = _
  rw [op_row,Matrix.one_apply]
  rfl

omit [Fintype ι] in
theorem collect_pos (ho : Function.Surjective label) {u : Config n → ℝ} (hu : ∀ x, 0 < u x)
    (i : ι) : 0 < ((mark label)ᵀ *ᵥ u) i := by
  obtain ⟨x,hx⟩ := ho i
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_pos'
  · intro y _
    simp only [transpose_apply,mark,of_apply]
    split <;> simp [le_of_lt (hu y)]
  · exact ⟨x,Finset.mem_univ _,by simp [mark,hx,hu x]⟩

theorem Rows.eigen (h : Rows label Z V) (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (pencil Z V (arg n α))ᵀ *ᵥ v = level n α • v := by
  obtain ⟨u,hu,he⟩ := eigen_op ha n
  refine ⟨_,collect_pos h.onto hu,?_⟩
  have e := congrArg Matrix.transpose (h.intertwine (parameter α))
  rw [transpose_mul,transpose_mul,op_symm] at e
  rw [arg,mulVec_mulVec,← e,← mulVec_mulVec,he,mulVec_smul]

theorem Rows.inverse_state {C : ℕ → Matrix ι ι ℝ} {P : ℕ → ℝ}
    (h : Rows label Z V) (hc : Table Z V m C P) (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (green m C P (arg n α))ᵀ *ᵥ v = (level n α)⁻¹ • v := by
  obtain ⟨v,hv,he⟩ := h.eigen ha
  have hp : 0 < level n α := div_pos
    (mul_pos (count_pos n) (energy_pos (by omega) ha (ring_ground α n)))
    (by have := ha.1; positivity)
  have eq := congrArg Matrix.transpose (hc.right (mul_pos (count_pos n) (parameter_pos ha)))
  rw [transpose_mul,transpose_one] at eq
  refine ⟨v,hv,(inv_smul_eq_iff₀ hp.ne').mpr ?_ |>.symm⟩
  rw [← mulVec_smul,← he,mulVec_mulVec]
  change _ = ((green m C P (count n * parameter α))ᵀ *
    (pencil Z V (count n * parameter α))ᵀ) *ᵥ v
  rw [eq,one_mulVec]

end
end Theory.KitaevPauli.Ring.GreenRows
