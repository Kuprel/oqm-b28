import InsetLineInterior

/-!
# The two adjacent-bit matrices

On the right only the case of the inner letter one occurs. On the left
the input and the output have opposite inner letters.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series} {e : ℝ} {left : Bool}

theorem weigh_add (D : Joint I J) (f g : I × J → I × J → ℝ) :
    weigh D (fun i k => f i k + g i k) = weigh D f + weigh D g := map_add (weigh D) f g

theorem weigh_sub (D : Joint I J) (f g : I × J → I × J → ℝ) :
    weigh D (fun i k => f i k - g i k) = weigh D f - weigh D g := map_sub (weigh D) f g

theorem weigh_mul (D : Joint I J) (c : ℝ) (f : I × J → I × J → ℝ) :
    weigh D (fun i k => c * f i k) = c * weigh D f := map_smul (weigh D) c f

def signed (a : Basis I) (Y : Matrix I I ℝ) :=
  Matrix.of fun i k => a.tag i * Y i k

theorem sign_first (a : Basis I) (Y : Matrix I I ℝ) (U : Matrix J J ℝ)
    (f : I × J → I × J → ℝ) :
    weigh (tensors Y U) (fun i k => a.tag i.1 * f i k) =
      weigh (tensors (signed a Y) U) f := by
  simp only [weigh,tensors,signed,of_apply,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

namespace SideData
variable (b : Basis J) (s : SideData I K H)

def bitTerm (left d c : Bool) (u : Series) (i k : I × J) :=
  s.base.tag i.1 * segment false (ext s.base c k.1) (b.col false k.2)
    (rim s.base left d i.1) (b.col false i.2) u u

def bits (left : Bool) (u : Series) (i k : I × J) :=
  if left then bitTerm b s true false true u i k + bitTerm b s true true false u i k
  else bitTerm b s false true true u i k

def sideBit (d c : Bool) :=
  (s.route.edge d)ᵀ * signed s.base s.Y * s.route.ap c

def localBits (left : Bool) :=
  if left then s.sideBit false true + s.sideBit true false else s.sideBit true true

def raw (left : Bool) := s.interior - (2:ℝ) • s.localBits left

variable {s} [DecidableEq I] [DecidableEq K]

theorem Good.bitTerm_eq (h : s.Good left e) (hu : Stops n u)
    {U : Matrix J J ℝ} (hs : Uᵀ = U) (d c : Bool) (hd : left ∨ d) :
    weigh (tensors s.Y U) (bitTerm b s left d c u) =
      nodes n (value (cut s.full b u) (s.sideBit d c) U) := by
  unfold bitTerm
  rw [sign_first,weigh_segment hu,use_open]
  simp only [h.ap_at b hu,h.rim_at b hu _ d hd,inner_box _ hs]
  rfl

theorem Good.bits_eq (h : s.Good left e) (hu : Stops n u)
    {U : Matrix J J ℝ} (hs : Uᵀ = U) :
    weigh (tensors s.Y U) (bits b s left u) =
      nodes n (value (cut s.full b u) (s.localBits left) U) := by
  cases left
  · exact h.bitTerm_eq b hu hs true true (Or.inr rfl)
  · change weigh _ (fun i k => bitTerm b s true false true u i k +
      bitTerm b s true true false u i k) = _
    rw [weigh_add,h.bitTerm_eq b hu hs _ _ (Or.inl rfl),h.bitTerm_eq b hu hs _ _ (Or.inl rfl),
      ← nodes_add]
    apply congrArg (nodes n)
    funext w
    exact (box_add_left _ _ _ _).symm

theorem Good.raw_eq (h : s.Good left e) (hu : Stops n u)
    {U : Matrix J J ℝ} (hs : Uᵀ = U) :
    weigh (tensors s.Y U) (forward b s left e false u) +
      weigh (tensors s.Y U) (s.later b false u) -
      2 * weigh (tensors s.Y U) (bits b s left u) =
      nodes n (value (cut s.full b u) (s.raw left) U) := by
  rw [h.interior_eq b hu hs,h.bits_eq b hu hs,← nodes_smul,← nodes_sub]
  apply congrArg (nodes n)
  funext w
  simp only [value,raw,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,box_sub_left,box_scalar_left]

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
