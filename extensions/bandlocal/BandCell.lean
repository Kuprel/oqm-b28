import BandGap

/-!
# A closed cell of fractions without a single passing pair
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

def InCell (N s k i : ℕ) :=
  0 < k ∧ s*k ≤ N*i ∧ N*i ≤ (s+1)*k

theorem cell_subset {s : ℕ} (hs : Inside N s x y) (ht : Inside N (s+1) x y)
    (hi : InCell N s k i) : Inside k i x y := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (inside_pos hs)
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr hi.1
  have h1 := mul_lt_mul_of_pos_right hs.1 hk
  have h2 := mul_lt_mul_of_pos_right ht.2 hk
  have h3 : (s:ℝ)*k ≤ (N:ℝ)*i := by exact_mod_cast hi.2.1
  have h4 : (N:ℝ)*i ≤ ((s:ℝ)+1)*k := by exact_mod_cast hi.2.2
  unfold Inside
  push_cast at h1 h2 ⊢
  constructor
  · apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [h1,h3]
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [h2,h4]

theorem cell_exists (hx : 0 < x) (hy : x < y) :
    ∀ᶠ N in atTop, ∃ s, Inside N s x y ∧ Inside N (s+1) x y := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1/(y-x)))] with N hn
  have h := (div_lt_iff₀ (sub_pos.mpr hy)).mp hn
  let z := x*((2*N:ℕ):ℝ)
  have hz : 0 ≤ z := by unfold z;positivity
  have hu : z + 2 < y*((2*N:ℕ):ℝ) := by
    unfold z
    push_cast
    linarith only [h]
  refine ⟨⌊z⌋₊+1,?_⟩
  have hl := Nat.lt_floor_add_one z
  have hf := Nat.floor_le hz
  simp only [Inside,Nat.cast_add,Nat.cast_one]
  unfold z at hl hf hu
  constructor <;> constructor <;> linarith only [hl,hf,hu]

theorem empty_cell (h : Gap n l a b) :
    ∀ᶠ N in atTop, ∃ s : ℕ, Inside N s a b ∧ Inside N (s+1) a b ∧
      ∀ k i, InCell N s k i → Loss n k l i := by
  obtain ⟨x,y,hx,hxy,_,hf⟩ := h
  filter_upwards [cell_exists hx hxy] with N hN
  obtain ⟨s,hs,ht⟩ := hN
  exact ⟨s,(hf N s hs).2,(hf N _ ht).2,
    fun k i hi => (hf k i (cell_subset hs ht hi)).1⟩

end
end Theory.KitaevCut.Band
