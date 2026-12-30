import RenewalMiddleBits

/-!
# Expressing both one-bit interactions as end symbols
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {n : ℕ} {u v : Series}

theorem along_segment (hv : Stops n v) (z : Bool) (p q a b u : Series) :
    along n v (a ⋆ᵣ clip z (middleOf p q u) ⋆ᵣ b) = segment z p q a b u v := by
  rw [← middle_pair hv,← along_one (hv.middleOf _ _),pair_comm,segment]

theorem along_plain (hv : Stops n v) (p q a b u : Series) :
    along n (middleOf a b v) (middleOf p q u) = segment false p q a b u v := by
  rw [← along_one (hv.middleOf _ _),pair_comm,segment,clip_false]

def leftBit (z : Bool) (p q a b u v : Series) :=
  if z then 0 else
    segment false (p ⋆ᵣ letter [true]) q (a ⋆ᵣ letter [false]) b u v +
    segment false (p ⋆ᵣ letter [false]) q (a ⋆ᵣ letter [true]) b u v

def rightBit (z : Bool) (p q a b u v : Series) :=
  if z then 0 else segment false p (letter [true] ⋆ᵣ q) a (letter [true] ⋆ᵣ b) u v

theorem left_bit (hu : Stops n u) (hv : Stops n v) (z : Bool) (p q a b : Series) :
    along n v (a ⋆ᵣ toggle (clip z (middleOf p q u)) ⋆ᵣ b) =
      leftBit z p q a b u v := by
  cases z
  · rw [clip_false,← middle_pair hv,along_first (hu.middleOf _ _),first_middle hv,
      first_middle hu,first_middle hv,first_middle hu,along_plain hv,along_plain hv]
    rfl
  · simp [toggle_clip,leftBit]

theorem right_bit (hu : Stops n u) (hv : Stops n v) (z : Bool) (p q a b : Series) :
    along n v (a ⋆ᵣ endOne (clip z (middleOf p q u)) ⋆ᵣ b) =
      rightBit z p q a b u v := by
  cases z
  · rw [clip_false,← middle_pair hv,along_final (hu.middleOf _ _),final_middle hv,
      final_middle hu,along_plain hv]
    rfl
  · simp [endOne_clip,rightBit]

theorem adjacent (hv : Stops n v) (p q a b u : Series) :
    middleOf p q u [] * along n v (a ⋆ᵣ b) = segment true p q a b u v := by
  rw [segment_closed,middle_root hv]

end
end Theory.KitaevCut.Renewal.Ends
