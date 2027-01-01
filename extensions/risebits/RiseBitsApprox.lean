import RiseBitsError

/-!
# From adjacent integer samples to a slope inequality
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

open Kink OneField ReflectCut BondMoment

variable {u v : V n} {q : ℝ}

variable {W Z : Cube c → ℕ} {z y : Cube (k+c) → ℤ}


theorem bracket {a : ℤ} {x : ℝ} (e : |x - (a:ℝ)| ≤ 2^205) :
    (((a / 2^204:ℤ):ℝ)-2)*2^204 ≤ x ∧ x < (((a / 2^204:ℤ):ℝ)+3)*2^204 := by
  have l : ((a / 2^204:ℤ):ℝ) * 2^204 ≤ (a:ℝ) := by
    exact_mod_cast (Int.le_ediv_iff_mul_le (by decide : 0 < (2:ℤ)^204)).mp (le_refl _)
  have r : (a:ℝ) < (((a / 2^204:ℤ):ℝ)+1) * 2^204 := by
    exact_mod_cast (Int.ediv_lt_iff_lt_mul (by decide : 0 < (2:ℤ)^204)).mp
      (show a / 2^204 < a / 2^204 + 1 by omega)
  rw [abs_le] at e
  constructor <;> linarith only [l,r,e.1,e.2]

theorem close (hn : k+c ≤ 25) (hw : fit k c W) (hz : fits k c Z = true)
    {v : V (k+c)} (hv : ∀ x, |(v - vec (join k c W)) x| ≤ vec (join k c Z) x) (hi : i ≤ k+c) :
    ((sample k c W i:ℝ)-2)*2^204 ≤ BondMoment.slope v i ∧
      BondMoment.slope v i < ((sample k c W i:ℝ)+3)*2^204 := by
  unfold sample
  apply bracket
  rw [CutDot.total_ok (by omega) hw hi,← pure hi]
  apply error hn hi
  · intro x
    change |(join k c W x : ℝ)| ≤ _
    have b := join_bound (W := W) (k := k) hw x
    have hb : |join k c W x| ≤ 2^113 := by rw [abs_of_nonneg b.1]; exact b.2.le
    exact_mod_cast hb
  · intro x
    refine (hv x).trans ?_
    obtain ⟨a,b,rfl⟩ := link_onto k c x
    unfold PackedCut.vec
    rw [join_link]
    have hb : raw width k (Z a) b ≤ 2^65 :=
      (raw_bound (by decide) (fit_at hz a) b).2.le
    exact_mod_cast hb

theorem increase (hn : k+c ≤ 25) (hw : fit k c W) (hz : fits k c Z = true)
    {v : V (k+c)} (hv : ∀ x, |(v - vec (join k c W)) x| ≤ vec (join k c Z) x) (hi : i < k+c)
    (h : sample k c W i + 5 ≤ sample k c W (i+1)) :
    BondMoment.slope v i < BondMoment.slope v (i+1) := by
  have b : (sample k c W i : ℝ) + 5 ≤ (sample k c W (i+1) : ℝ) := by exact_mod_cast h
  exact lt_of_lt_of_le (close hn hw hz hv hi.le).2 (le_trans
    (mul_le_mul_of_nonneg_right (by linarith only [b]) (by norm_num : (0:ℝ) ≤ 2^204))
    (close hn hw hz hv hi).1)

end
end Theory.KitaevCut.RiseBits
