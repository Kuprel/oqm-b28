import ArmMapLevels

/-! Strict comparisons persist under rational approximation of all entries. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
abbrev Data (n m : ℕ) := Cube n → Cube m → ℚ

def embed (Z : Data n m) : Rect n m := Matrix.of fun i j => (Z i j : ℝ)

theorem dense (n m : ℕ) : DenseRange (embed (n := n) (m := m)) := by
  have one : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have row : DenseRange (Pi.map (fun _ : Cube m => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => one)
  exact DenseRange.piMap (fun _ : Cube n => row)

theorem open_all {X I : Type} [TopologicalSpace X] [Finite I] (P : I → X → Prop)
    (h : ∀ i, IsOpen {x | P i x}) : IsOpen {x | ∀ i, P i x} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite h

theorem solid_open {X : Type} [TopologicalSpace X] {B : X → ℝ}
    {Z W : X → Rect n m} (hB : Continuous B) (hZ : Continuous Z)
    (hW : Continuous W) (a K : ℝ) :
    IsOpen {x | Solid a (B x) K (Z x) (W x)} := by
  unfold Solid
  refine open_all _ (fun i => open_all _ (fun j => ?_))
  have h1 := isOpen_lt (continuous_const (y := (0:ℝ))) (hZ.matrix_elem i j)
  have h2 := isOpen_lt (continuous_const (y := (0:ℝ))) (hW.matrix_elem i j)
  have h3 := (continuous_const (y := arm a n)).matrix_mul hZ
  have h4 := hW.matrix_mul ((continuous_signed m).comp hB)
  have h5 := isOpen_lt (h3.matrix_elem i j) (((continuous_const (y := K)).mul
    (hZ.matrix_elem i j)).add (h4.matrix_elem i j))
  exact h1.inter (h2.inter h5)

theorem rational {Z W : Rect n m} (h : Solid a b K Z W) :
    ∃ A B : Data n m, Solid a b K (embed A) (embed B) := by
  let S := {x : Rect n m × Rect n m | Solid a b K x.1 x.2}
  have ho : IsOpen S := solid_open continuous_const continuous_fst continuous_snd a K
  obtain ⟨⟨A,B⟩,hp⟩ := ((dense n m).prodMap (dense n m)).exists_mem_open ho ⟨(Z,W),h⟩
  exact ⟨A,B,hp⟩

theorem segment {Z W : Rect n m} (h : Solid a b K Z W) :
    ∃ l r : ℚ, b ∈ Ioo (l:ℝ) r ∧ Solid a l K Z W ∧ Solid a r K Z W := by
  have ho : IsOpen {x | Solid a x K Z W} :=
    solid_open continuous_id continuous_const continuous_const a K
  obtain ⟨d,e,⟨hd,he⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h)
  obtain ⟨l,hdl,hl⟩ := exists_rat_btwn hd
  obtain ⟨r,hr,hre⟩ := exists_rat_btwn he
  exact ⟨l,r,⟨hl,hr⟩,hs ⟨hdl,hl.trans he⟩,hs ⟨hd.trans hr,hre⟩⟩

end
end Theory.KitaevCut.ArmMap
