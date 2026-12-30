import InsetLampTest

/-!
# Reading a transposed column block

The transition matrices used in the stationarity test are read
directly from the same root rows as the storage test.
-/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Ends Ends.Basis Ends.Line Matrix Board Minor
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N} {A : Board}
    {X : Matrix I J ℝ} {u m k d : ℕ} {e : ℝ}

theorem fit_colsT (ha : Fits m k A) (hl : d+u ≤ k) :
    Fits u m (colsT m d A) := by
  refine ⟨fun _ _ => rfl,fun i hi j hj => ?_⟩
  exact ha.limit j hj (d+i) (by omega)

theorem cols_trans (ha : Near p q A u X e) :
    Near q p (colsT p.n 0 A) u Xᵀ e := by
  refine ⟨fit_colsT ha.fits (by omega),ha.scale,fun j i => ?_⟩
  simpa only [Matrix.sub_apply,transpose_apply,Board.mat,of_apply,colsT,zero_add] using
    ha.close i j

theorem cols_step [DecidableEq I] {a : Basis I}
    (ha : Near p p.extra A u a.ports.root e) (z : Bool) :
    Near p p (colsT p.n (if z then 1+p.n else 1) A) u (a.trans z)ᵀ e := by
  refine ⟨fit_colsT ha.fits ?_,ha.scale,fun j i => ?_⟩
  · change (if z then 1+p.n else 1)+p.n ≤ 1+2*p.n
    split <;> omega
  have hv : p.extra.val (.inr (z,j)) = (if z then 1+p.n else 1)+p.val j := by
    cases z <;> simp [Frame.extra,Frame.plus,Frame.times,Frame.bit,Frame.single,Nat.add_assoc]
  have he := ha.close i (.inr (z,j))
  change |a.trans z i j - (A.cell (p.val i) (p.extra.val (.inr (z,j))):ℝ)/u| ≤ e at he
  rw [hv] at he
  exact he

theorem front_eq (h m n d : ℕ) (A B : Guard.Rows) :
    front h m n d A B =
      left h m (colsT h d (slab (width h) A)) (slab n B) := by
  simp only [front,fast,bilinear_eq,pick_eq,Nat.cast_mul]
  rfl

theorem across_eq (m n : ℕ) (A B : Guard.Rows) :
    across m n A B =
      right m (width m) (colsT m 0 (slab (width m) A)) (slab n B) := by
  simp only [across,fast,bilinear_eq,pick_eq,Nat.cast_mul,Board.right,Board.mix,colsT,Nat.zero_add]
  rfl

theorem extend_ok (ha : Fits k m A) (u : ℕ) : Fits u m (extend k A) := by
  constructor
  · intro i _
    by_cases hi : i < k
    · simp only [extend,hi,ite_true,ha.packed i hi]
    · simp only [extend,hi,ite_false]
      simpa only [Int.zero_mul] using (pack_const m 0).symm
  · intro i _ j hj
    by_cases hi : i < k
    · simpa only [extend,hi,ite_true] using ha.limit i hi j hj
    · simp [extend,hi]

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal
