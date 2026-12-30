import InsetArchPorts

/-!
# Inserting a term and its transpose
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Board Ends Ends.Line
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {p : Frame I} {q : Frame J} {r : Frame K}
    {R : Matrix I K ℝ} {S : Matrix J K ℝ} {X : Matrix I J ℝ}
    {A : Board} {u i j : ℕ} {a : ℝ}

def twiceSum (V : Matrix K K ℝ) := V+Vᵀ

theorem Near.place (h : Near p q A u X a) (l : Loc p r i R) (t : Loc q r j S)
    (ha : 0 ≤ a) :
    Near r r (Arch.place i p.n j q.n A) u (Rᵀ*X*S) a := by
  rw [Matrix.mul_assoc]
  exact (h.put_cols t ha).put_rows l ha

theorem Near.both (h : Near p q A u X a) (l : Loc p r i R) (t : Loc q r j S)
    (ha : 0 ≤ a) :
    Near r r (Arch.both i p.n j q.n A) u (twiceSum (Rᵀ*X*S)) (a+a) := by
  have hh := (h.place l t ha).add (h.turn.place t l ha)
  simp only [twiceSum,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,Matrix.mul_assoc] at hh
  exact hh

omit [Fintype K] in
theorem twice_add (X Y : Matrix K K ℝ) : twiceSum X + twiceSum Y = twiceSum (X+Y) := by
  rw [twiceSum,twiceSum,twiceSum,transpose_add,add_add_add_comm]

omit [Fintype K] in
theorem twice_sub (X Y : Matrix K K ℝ) : twiceSum X - twiceSum Y = twiceSum (X-Y) := by
  rw [twiceSum,twiceSum,twiceSum,transpose_sub,add_sub_add_comm]

omit [Fintype K] in
theorem twice_scale (X : Matrix K K ℝ) (c : ℝ) :
    c • twiceSum X = twiceSum (c • X) := by
  rw [twiceSum,twiceSum,transpose_smul,smul_add]

end
end Theory.KitaevCut.Inset.Machine.Iron
