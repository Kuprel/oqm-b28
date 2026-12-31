import CrowdingClash

/-!
# A pair of square couplings with the same distinguished index
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

variable {S : Finset ℕ}

def sample (a b : ℝ) (N i : ℕ) := a + (i:ℝ)*(b-a)/N

theorem sample_mem (ha : a ≤ b) (hN : 0 < N) (hi : i ≤ N) :
    sample a b N i ∈ Icc a b := by
  have h := sub_nonneg.mpr ha
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  rw [sample,← le_sub_iff_add_le',div_le_iff₀ h0,mul_comm (b-a)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) h

theorem sample_gap (ha : a ≤ b) (N : ℕ) (hi : i < j) :
    (b-a)/N ≤ sample a b N j - sample a b N i := by
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  rw [sample,sample,add_sub_add_left_eq_sub,← sub_div,← sub_mul]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (sub_nonneg.mpr ha) (by linarith only [h])) (Nat.cast_nonneg _)

theorem repeat_on_grid {f : ℕ → ℕ} (h : ∀ j ≤ S.card, f j ∈ S) :
    ∃ i j, i < j ∧ j ≤ S.card ∧ f i = f j := by
  have hm : Set.MapsTo f (↑(range (S.card+1)) : Set ℕ) (↑S : Set ℕ) :=
    fun _ hj => h _ (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨i,hi,j,hj,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by rw [card_range];omega) hm
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,Nat.le_of_lt_succ (mem_range.mp hj),he⟩
  · exact ⟨j,i,h,Nat.le_of_lt_succ (mem_range.mp hi),he.symm⟩

theorem repeat_heavy (ha : a < b)
    (pick : ∀ x ∈ Icc a b, ∃ i ∈ S, Heavy n k i (x^2)) :
    0 < S.card ∧ ∃ x y : ℝ, a ≤ x ∧ x < y ∧ y ≤ b ∧ (b-a)/S.card ≤ y-x ∧
      ∃ i ∈ S, Heavy n k i (x^2) ∧ Heavy n k i (y^2) := by
  obtain ⟨m,hm,_⟩ := pick a (left_mem_Icc.mpr ha.le)
  have hN := Finset.card_pos.mpr (show S.Nonempty from ⟨m,hm⟩)
  let f := sample a b S.card
  have hv : ∀ j ≤ S.card, ∃ i ∈ S, Heavy n k i ((f j)^2) :=
    fun j hj => pick _ (sample_mem ha.le hN hj)
  choose! g hg hg' using hv
  obtain ⟨i,j,hij,hj,he⟩ := repeat_on_grid hg
  have hi := hij.le.trans hj
  have h := sample_gap ha.le S.card hij
  have h0 : 0 < (b-a)/S.card := div_pos (sub_pos.mpr ha) (Nat.cast_pos.mpr hN)
  exact ⟨hN,f i,f j,(sample_mem ha.le hN hi).1,sub_pos.mp (h0.trans_le h),
    (sample_mem ha.le hN hj).2,h,g i,hg i hi,hg' i hi,by rw [he]; exact hg' j hj⟩

end
end Theory.KitaevCut.Crowding
