import RenewalCommonMiddle

/-!
# Open and closed middle words

An open middle ranges over all words. A closed one uses only the empty
word, so the resulting form is a product of two scalar cut coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {u v f g : Series} {n : ℕ}

def clip (z : Bool) (f : Series) := if z then mask closedGate f else f

theorem clip_false (f : Series) : clip false f = f := rfl

theorem clip_true (f : Series) : clip true f = f [] • letter [] := retain_empty f

theorem Stops.clip (hf : Stops n f) (z : Bool) : Stops n (clip z f) := by
  cases z
  · exact hf
  · exact hf.masked _

theorem clip_root (f : Series) : pair 1 (clip true f) g = f [] * g [] := by
  rw [clip_true,scale_pair,pair_letter]
  simp [coord]

theorem clip_swap (z : Bool) (f g : Series) :
    pair 1 (clip z f) g = pair 1 (clip z g) f := by
  cases z
  · exact pair_comm _ _
  · rw [clip_root,clip_root,_root_.mul_comm]

theorem clip_flip (z : Bool) (f : Series) :
    clip z (reflected f) = reflected (clip z f) := by
  cases z
  · rfl
  · funext w
    cases w <;> simp [clip,mask,closedGate,reflected]

def segment (z : Bool) (p q d e u v : Series) :=
  pair 1 (clip z (middleOf p q u)) (middleOf d e v)

def inserted (z : Bool) (p q a b u : Series) :=
  a ⋆ᵣ clip z (middleOf p q u) ⋆ᵣ b

theorem segment_swap (z : Bool) (p q d e u v : Series) :
    segment z p q d e u v = segment z d e p q v u := clip_swap _ _ _

theorem segment_closed (p q d e u v : Series) :
    segment true p q d e u v = middleOf p q u [] * middleOf d e v [] := clip_root _

theorem segment_flip (hu : Stops n u) (hv : Stops n v) (z : Bool) (p q d e : Series) :
    segment z (reflected q) (reflected p) (reflected e) (reflected d)
      (reflected u) (reflected v) = segment z p q d e u v := by
  rw [segment,middle_rev hu,middle_rev hv,clip_flip,pair_reverse,segment]

theorem inserted_flip (hu : Stops n u) (z : Bool) (p q a b : Series) :
    inserted z (reflected q) (reflected p) (reflected b) (reflected a)
      (reflected u) = reflected (inserted z p q a b u) := by
  rw [inserted,inserted,middle_rev hu,clip_flip,Tree.reflected_mul,Tree.reflected_mul,assoc]

theorem inserted_pair (hv : Stops n v) (z : Bool) (p q a b u : Series) :
    pair 1 (inserted z p q a b u) v = segment z p q a b u v := by
  rw [inserted,pair_comm,along_one hv,← middle_pair hv,segment,pair_comm,
    along_one (hv.middleOf _ _)]

end
end Theory.KitaevCut.Renewal.Ends
