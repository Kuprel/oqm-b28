import BandReturn

/-!
# A subinterval with failure at every walk length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

open Cluster

theorem inside_pos (h : Inside k i a b) : 0 < k := by
  by_contra! he
  obtain rfl := Nat.eq_zero_of_le_zero he
  have hl := h.2
  simp at hl
  exact (Nat.cast_nonneg i).not_gt hl

theorem inside_div (hk : 0 < k) :
    Inside k i x y ↔ (i:ℝ)/((2*k:ℕ):ℝ) ∈ Ioo x y := by
  have h : (0:ℝ) < ((2*k:ℕ):ℝ) := by positivity
  rw [Inside,Set.mem_Ioo,lt_div_iff₀ h,div_lt_iff₀ h]

theorem short_avoid (K : ℕ) (hxy : x < y) (hy : y < 1) :
    ∃ u v : ℝ, x ≤ u ∧ u < v ∧ v ≤ y ∧
      ∀ k i : ℕ, Inside k i u v → K ≤ k ∧ Inside k i x y := by
  let A := (Finset.range K) ×ˢ (Finset.range (2*K))
  let S := A.image (fun q => (q.2:ℝ) / ((2*q.1:ℕ):ℝ))
  obtain ⟨z,hz,hz'⟩ := (Set.Ioo_infinite hxy).exists_notMem_finset S
  have ho : IsOpen (Ioo x y ∩ (S : Set ℝ)ᶜ) := isOpen_Ioo.inter (S.finite_toSet.isClosed.isOpen_compl)
  obtain ⟨u,v,huv,hs⟩ := ho.exists_Ioo_subset ⟨z,hz,hz'⟩
  have hh : Ioo u v ⊆ Ioo x y := hs.trans Set.inter_subset_left
  have he := (Set.Ioo_subset_Ioo_iff huv).mp hh
  refine ⟨u,v,he.1,huv,he.2,fun k i hi => ?_⟩
  have hk := inside_pos hi
  have hm := (inside_div hk).mp hi
  have hd := hh hm
  refine ⟨?_,(inside_div hk).mpr hd⟩
  by_contra! hl
  have hj : i < 2*k := Nat.cast_lt.mp
    ((div_lt_one (by positivity : (0:ℝ) < ((2*k:ℕ):ℝ))).mp (hd.2.trans hy))
  apply (hs hm).2
  exact Finset.mem_image.mpr ⟨(k,i),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hl,Finset.mem_range.mpr (by omega)⟩,rfl⟩

def Gap (n l : ℕ) (a b : ℝ) :=
  ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
    ∀ k i, Inside k i u v → Loss n k l i ∧ Inside k i a b

theorem gap (hf : Full n l a b) : Gap n l a b := by
  obtain ⟨x,y,hx,hxy,hy,h⟩ := hf
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  obtain ⟨u,v,hu,huv,hv,ha⟩ := short_avoid K hxy hy
  refine ⟨u,v,hx.trans_le hu,huv,hv.trans_lt hy,fun k i hi => ?_⟩
  exact hK k (ha k i hi).1 i (ha k i hi).2

end
end Theory.KitaevCut.Band
