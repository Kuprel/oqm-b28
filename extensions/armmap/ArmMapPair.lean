import ArmPairWitness

/-! Pairing a rectangular upper comparison with the two positive eigenvectors. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
abbrev Rect (n m : ℕ) := Matrix (Cube n) (Cube m) ℝ

def test (a b K : ℝ) (Z W : Rect n m) :=
  ∀ i j, (arm a n * Z) i j ≤ K * Z i j + (W * D b m) i j

def Upper (a b K : ℝ) (n m : ℕ) : Prop :=
  ∃ Z W : Rect n m, (∀ i j, 0 ≤ Z i j) ∧ (∃ i j, 0 < Z i j) ∧
    (∀ i j, 0 ≤ W i j) ∧ test a b K Z W

def Solid (a b K : ℝ) (Z W : Rect n m) : Prop :=
  ∀ i j, 0 < Z i j ∧ 0 < W i j ∧ (arm a n * Z) i j < K * Z i j + (W * D b m) i j

theorem Solid.upper {Z W : Rect n m} (h : Solid a b K Z W) : Upper a b K n m :=
  ⟨Z,W,fun i j => (h i j).1.le,⟨vac n,vac m,(h _ _).1⟩,
    fun i j => (h i j).2.1.le,fun i j => (h i j).2.2.le⟩

theorem pair_pos (hu : ∀ i, 0 < u i) (hw : ∀ j, 0 < w j) {Z : Rect n m}
    (hn : ∀ i j, 0 ≤ Z i j) (hp : ∃ i j, 0 < Z i j) :
    0 < u ⬝ᵥ Z *ᵥ w := by
  obtain ⟨i,j,hij⟩ := hp
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hu k).le
    (Finset.sum_nonneg (fun l _ => mul_nonneg (hn k l) (hw l).le)))
    ⟨i, Finset.mem_univ _, mul_pos (hu i) ?_⟩
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hn i l) (hw l).le)
    ⟨j, Finset.mem_univ _, mul_pos hij (hw j)⟩

theorem compare (ha : 0 < a) (hu : Good (arm a n) u s) (hw : Good (D b m) w r)
    {Z W : Rect n m} (h : test a b K Z W) :
    s * (u ⬝ᵥ Z *ᵥ w) ≤ K * (u ⬝ᵥ Z *ᵥ w) + r * (u ⬝ᵥ W *ᵥ w) := by
  obtain ⟨Y,hY⟩ := has_site ha n
  have hl : u ⬝ᵥ (arm a n * Z) *ᵥ w ≤ u ⬝ᵥ (K • Z + W * D b m) *ᵥ w :=
    dotProduct_le_dotProduct_of_nonneg_left
      (fun i => dotProduct_le_dotProduct_of_nonneg_right (h i) hw.nonneg) hu.nonneg
  rw [← mulVec_mulVec,symm_dot hY.dsym,hu.eig,smul_dotProduct,add_mulVec,smul_mulVec,
    ← mulVec_mulVec,hw.eig,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul] at hl
  exact hl

theorem bound (ha : 0 < a) (hb : 0 < b)
    (hu : Good (arm a n) u s) (hw : Good (D b m) w r)
    (h : Upper a b K n m) (hr : r ≤ 0) : s ≤ K := by
  obtain ⟨Z,W,hZ,hp,hW,h⟩ := h
  obtain ⟨Y,hY⟩ := has_site ha n
  have hp' := pair_pos (hu.pos hY.neg hY.conn) (hw.pos (site hb m).neg (site hb m).conn) hZ hp
  have nn : 0 ≤ u ⬝ᵥ W *ᵥ w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hu.nonneg i) (Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (hw.nonneg j))
  exact le_of_mul_le_mul_right ((compare ha hu hw h).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hr nn))) hp'

end
end Theory.KitaevCut.ArmMap
