import InsetArrayBlock

/-!
# Precision of the dual comparison

All errors are entrywise. The bound for the loss matrix includes
the accumulation over all rows of the lifted rectangle.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Block
open Ends.Line Matrix Minor Board
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {r : Frame J} {s : Frame N} {b : Block}
    {D : Matrix I I ℝ} {Q : Matrix J J ℝ}

theorem Checked.phase (g : b.Checked p.n r.n s.n)
    (hr : 0 < r.n) (hu : r.n ≤ 128)
    (hq : Near r r (slab r.n b.Q) scale Qᵀ (1/2^157)) :
    Near (p.times r) s (slab s.n b.U) scale
      (bundle fun t => b.witness p r s t * Q) (1/2^125) := by
  have hc := g.first
  simp only [Block.first,spin_eq] at hc
  have hh := (hq.right g.exact hr).trim g.fu (room (le_trans hu (by decide))) hc
  rw [transpose_transpose] at hh
  apply hh.widen
  rw [cap_value,cap_value]
  have ht : (r.n:ℝ) ≤ 128 := by exact_mod_cast hu
  norm_num [error,residue]
  linarith only [ht]

theorem Checked.image (g : b.Checked p.n r.n s.n)
    (hr : 0 < r.n) (hu : r.n ≤ 128) (hp : p.n ≤ 512)
    (hd : Near p p (slab p.n b.D) scale D 0)
    (hq : Near r r (slab r.n b.Q) scale Qᵀ (1/2^157)) :
    Near (p.times r) s (slab s.n b.E) scale
      (bundle fun t => D * b.witness p r s t * Q) (1/2^91) := by
  have hc := g.second
  simp only [Block.second,advance_eq] at hc
  have hh := (hd.left (g.phase hr hu hq) hr).trim g.fe (room (le_trans hp (by decide))) hc
  simp only [Matrix.mul_assoc]
  apply hh.widen
  rw [cap_value,cap_value]
  have ht : (p.n:ℝ) ≤ 512 := by exact_mod_cast hp
  norm_num [error,residue]
  linarith only [ht]

theorem Checked.output (g : b.Checked p.n r.n s.n)
    (hr : 0 < r.n) (hu : r.n ≤ 128) (hp : p.n ≤ 512) (hpr : p.n*r.n ≤ 32768)
    (hd : Near p p (slab p.n b.D) scale D 0)
    (hq : Near r r (slab r.n b.Q) scale Qᵀ (1/2^157)) :
    let Y := fun t => D * b.witness p r s t * Q
    Box (bundle Y - bundle (b.target p r s)) (1/2^90) ∧
    Near s s (slab s.n b.G) scale (paired (b.witness p r s) Y) (1/2^51) := by
  have he := g.image hr hu hp hd hq
  constructor
  · have hh := he.close.plus g.tight
    rw [sub_add_sub_cancel] at hh
    exact hh.weaken (by norm_num)
  · have hc (i : ℕ) (hi : i < s.n) := g.gram i hi
    simp only [Block.gram,Bool.and_eq_true,loss_eq] at hc
    have hh := (g.exact.tmul he).trim g.fg (room (le_trans hpr (by decide)))
      (fun i hi => (hc i hi).2)
    apply hh.widen
    rw [cap_value,cap_value]
    have ht : ((p.times r).n:ℝ) ≤ 32768 := by
      exact_mod_cast (show (p.times r).n ≤ 32768 from hpr)
    norm_num [error,residue]
    linarith only [ht]

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Block
