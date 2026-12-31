import InsetHubProduct

/-!
# Source data for the compressed products
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Hub
open Metal Board Minor Matrix Ends Ends.Line KitaevCheck Rotor
noncomputable section

structure Facts (b : Hub) (a : Rotor) (z : Shell.Rect) (f : Low) (v : Motion)
    (c : Relay) (u : Storage) (n m : ℕ) : Prop where
  checked : b.Checked a z f v c n (88+m)
  low : f.Checked a.s z n u c
  aux : a.Checked v c n (88+m)
  system : c.Checked n (88+m) 1
  short : n ≤ 40
  height : 88+m ≤ 120
  common : Near ((Frame.ord n).times (layout m)) Frame.single (slab 1 c.X) scale
    (bundle fun _ => gram (a.s.basis n) (a.engine m)) (1/2^167)

variable {b : Hub} {a : Rotor} {z : Shell.Rect} {f : Low} {v : Motion}
    {c : Relay} {u : Storage} {n m : ℕ}

theorem Facts.unpack (h : b.Facts a z f v c u n m) :
    Near (Frame.ord n) (layout m) (slab (88+m) b.G) scale
      (gram (a.s.basis n) (a.engine m)) (1/2^167) := by
  have ht := h.checked.common
  simp only [Hub.common,Bool.and_eq_true,every_eq,decide_eq_true_eq] at ht
  refine ⟨clipped_fit (fun i hi => (ht i hi).1),scale_pos,fun i j => ?_⟩
  change |gram (a.s.basis n) (a.engine m) i j - ((slab (88+m) b.G).cell i
    ((layout m).val j):ℝ)/scale| ≤ _
  rw [(ht i i.isLt).2 _ ((layout m).bound j)]
  exact h.common.close (i,j) ()

theorem Facts.Tt (h : b.Facts a z f v c u n m) :
    Near (layout m) (Frame.ord n) (slab n b.Tt) scale (a.T n m)ᵀ (1/2^223) := by
  have ht := h.checked.mirror
  simp only [mirror,Bool.and_eq_true,every_eq,decide_eq_true_eq] at ht
  refine ⟨clipped_fit (fun j hj => (ht j hj).1),scale_pos,fun j i => ?_⟩
  change |a.T n m i j - ((slab n b.Tt).cell ((layout m).val j) i:ℝ)/scale| ≤ _
  rw [(ht _ ((layout m).bound j)).2 i i.isLt]
  exact h.aux.view.close i j

theorem Facts.original (h : b.Facts a z f v c u n m) (i : ℕ) (hi : i < n) :
    (clipped n (2^230) b.Z i = true ∧ clipped n (2^225) b.E i = true) ∧
      ∀ j < n, (slab n b.Z).cell i j = z i j * (2:ℤ)^144 ∧
        (slab n b.E).cell i j =
          if i = a.s.vacuum ∧ j = a.s.vacuum then (scale:ℤ) else 0 := by
  simpa only [Hub.original,Bool.and_eq_true,every_eq,decide_eq_true_eq] using
    h.checked.original i hi

theorem Facts.Z (h : b.Facts a z f v c u n m) :
    Near (Frame.ord n) (Frame.ord n) (slab n b.Z) scale ((Low.withZ a.s z).weighted n) 0 := by
  refine ⟨clipped_fit (fun i hi => (h.original i hi).1.1),scale_pos,fun i j => ?_⟩
  simp only [Matrix.sub_apply,Board.mat,of_apply,Frame.ord,((h.original _ i.isLt).2 _ j.isLt).1,
    Shell.Side.weighted,Low.withZ]
  apply le_of_eq
  rw [abs_eq_zero]
  norm_num [scale]
  ring

theorem Facts.E (h : b.Facts a z f v c u n m) :
    Near (Frame.ord n) (Frame.ord n) (slab n b.E) scale
      (unitForm (a.s.basis n).read) 0 := by
  refine ⟨clipped_fit (fun i hi => (h.original i hi).1.2),scale_pos,fun i j => ?_⟩
  simp only [Matrix.sub_apply,Board.mat,of_apply,Frame.ord,((h.original _ i.isLt).2 _ j.isLt).2,
    unitForm,pull,Matrix.mul_one,Matrix.mul_apply,Fintype.sum_unique,
    transpose_apply,Shell.Side.basis,of_apply]
  by_cases hi : i.val = a.s.vacuum <;> by_cases hj : j.val = a.s.vacuum <;>
    norm_num [hi,hj,scale]

end
end Theory.KitaevCut.Inset.Machine.Iron.Hub
