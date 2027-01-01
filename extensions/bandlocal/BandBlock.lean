import BandConsecutive

/-!
# Integer blocks repeating at every positive dilation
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

theorem inside_scale (h : Inside k i x y) (hj : 0 < j) :
    Inside (k*j) (i*j) x y := by
  have h' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  unfold Inside
  rw [← Nat.mul_assoc,Nat.cast_mul (2*k) j,Nat.cast_mul i j,← mul_assoc x,← mul_assoc y]
  exact ⟨mul_lt_mul_of_pos_right h.1 h',mul_lt_mul_of_pos_right h.2 h'⟩

def Stuck (n k l i : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → Loss n (k*j) l (i*j)

def Row (n k l : ℕ) (a b : ℝ) (i : ℕ) : Prop :=
  Inside k i a b ∧ Stuck n k l i

theorem repeatable (hf : Full n l a b) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ ∀ᶠ k in atTop, ∀ i,
      Inside k i x y → Row n k l a b i := by
  obtain ⟨x,y,hx,hxy,hy,h⟩ := hf
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨x,y,hx,hxy,hy,?_⟩
  filter_upwards [eventually_ge_atTop K] with k hk i hi
  exact ⟨(hK k hk _ hi).2,fun j hj =>
    (hK (k*j) (hk.trans (Nat.le_mul_of_pos_right k hj)) _ (inside_scale hi hj)).1⟩

def Block (n k l B : ℕ) (a b : ℝ) : Prop :=
  ∃ s w : ℕ, k ≤ B*w ∧ ∀ i, s ≤ i → i < s+w → Row n k l a b i

theorem subblock (hx : 0 < x) (hxy : x < y) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ k in atTop,
      ∃ s w : ℕ, k ≤ B*w ∧ ∀ i, s ≤ i → i < s+w → Inside k i x y := by
  let u := y-x
  have hu : 0 < u := sub_pos.mpr hxy
  obtain ⟨B,hB⟩ := exists_nat_gt (2/u)
  have hb := (div_lt_iff₀ hu).mp hB
  have hp := (show (0:ℝ) < B from (by positivity : 0 < 2/u).trans hB)
  refine ⟨B,Nat.cast_pos.mp hp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/u))]
    with k hk
  have h1 := (div_lt_iff₀ hu).mp hk
  let z := x*((2*k:ℕ):ℝ)
  have hz : 0 ≤ z := by unfold z;positivity
  refine ⟨⌊z⌋₊+1,⌊(k:ℝ)*u⌋₊,?_,?_⟩
  · have he := Nat.lt_floor_add_one ((k:ℝ)*u)
    have hf : (k:ℝ) * u / 2 < (⌊(k:ℝ)*u⌋₊:ℝ) := by linarith only [he,h1]
    have hg := mul_lt_mul_of_pos_left hf hp
    have hh := mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have hr : (k:ℝ) ≤ B*(⌊(k:ℝ)*u⌋₊:ℝ) := by linarith only [hg,hh]
    exact_mod_cast hr
  intro i hi hi'
  have hi1 : (⌊z⌋₊:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hi2 : (i:ℝ) < (⌊z⌋₊:ℝ)+1+⌊(k:ℝ)*u⌋₊ := by exact_mod_cast hi'
  refine ⟨(Nat.lt_floor_add_one z).trans_le hi1,?_⟩
  have hd := Nat.floor_le hz
  have hw := Nat.floor_le (show (0:ℝ) ≤ (k:ℝ)*u by positivity)
  have hq : z + 2*((k:ℝ)*u) = y*((2*k:ℕ):ℝ) := by unfold z u;push_cast;ring
  linarith only [hi2,hd,hw,hq,h1]

theorem blocks (hf : Full n l a b) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ k in atTop, Block n k l B a b := by
  obtain ⟨x,y,hx,hxy,_,h⟩ := Band.repeatable hf
  obtain ⟨B,hB,hblock⟩ := subblock hx hxy
  refine ⟨B,hB,?_⟩
  filter_upwards [h,hblock] with k hk hk'
  obtain ⟨s,w,hw,hi⟩ := hk'
  exact ⟨s,w,hw,fun i hi1 hi2 => hk i (hi i hi1 hi2)⟩

end
end Theory.KitaevCut.Band
