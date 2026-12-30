import RenewalSymbolFlip

/-!
# Identifying the right metric

Form all right substitutions from one symmetric matrix. The window
identity is a consequence of the definition of this multiplier, and
the upper and lower estimates are finite storage tests.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J L R : Type} [Fintype I] [Fintype J]
variable {r : ℝ} {n : ℕ} {u : Series}
variable {p : I → Series} {l : Matrix Unit I ℝ} {H : Matrix J J ℝ}

def rightPart (q : J → Series) (H : Matrix J J ℝ) (k : J × J) : Part :=
  ⟨H k.2 k.1,openGate,empty,q k.2,empty,q k.1⟩

def metric (r : ℝ) (q : J → Series) (H : Matrix J J ℝ) :=
  operator r openGate (rightPart q H)

omit [Fintype I] in
theorem metric_symmetric (hr : r ≠ 0) (q : J → Series) (hh : Hᵀ = H) :
    Transfer.Symmetric r (metric r q H).act := by
  apply symmetric_list hr (Equiv.prodComm J J)
  rintro ⟨i,j⟩
  have he : H i j = H j i := by
    exact congrArg (fun A : Matrix J J ℝ => A j i) hh
  simp [rightPart,Part.swap,he]

theorem unit_box (l : Matrix Unit I ℝ) (H : Matrix J J ℝ) (X : Matrix I J ℝ) :
    box (unitForm l) H X = ∑ i, ∑ j, H j i * ((l * X) () i * (l * X) () j) := by
  have he : box (unitForm l) H X = box (1 : Matrix Unit Unit ℝ) H (l * X) := by
    simp only [unitForm,pull,box,Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_one]
  rw [he,box,Matrix.mul_one]
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => _root_.mul_comm _ _)

theorem metric_eq (hr : r ≠ 0) (hl : Reads l p) (hu : Stops n u)
    (q : J → Series) (H : Matrix J J ℝ) :
    pair r ((metric r q H).act u) u =
      nodes n (value (split (along n (coord r u)) p q) (unitForm l) H) := by
  rw [pair_comm,metric,pair_list hu,Fintype.sum_prod_type]
  have hp (i j : J) :
      pair r (mask openGate u) (((rightPart q H (i,j)).scaled r).act (mask openGate u)) =
      ∑ w ∈ words n, H j i * (branch n r u empty (q i) w * branch n r u empty (q j) w) := by
    simp only [mask_open,Part.scaled,rightPart,pair_term hr hu hu,node_sum,
      Pi.mul_apply,Finset.mul_sum]
  simp only [hp]
  have hv (w : Word) : value (split (along n (coord r u)) p q) (unitForm l) H w =
      ∑ i, ∑ j, H j i * (branch n r u empty (q i) w * branch n r u empty (q j) w) := by
    unfold Reads at hl
    rw [value,unit_box,split_map_left,hl]
    rfl
  rw [node_sum]
  simp only [hv]
  rw [Finset.sum_comm (s := words n)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

variable [Fintype L] [Fintype R] {a : Side I L} {b : Side J R} {m P : ℝ}

theorem metric_window (hr : r ≠ 0) (ha : Sound a true) (hb : Sound b false)
    (ht : Stores b (H - m • unitForm b.vac)) (ht' : Stores b (P • unitForm b.vac - H)) :
    Window r m P (metric r b.col H).act := by
  apply cost_window ha hb ht ht'
  intro j u hu
  exact metric_eq hr ha.read (n := depth j) hu _ _

end
end Theory.KitaevCut.Renewal.Ends
