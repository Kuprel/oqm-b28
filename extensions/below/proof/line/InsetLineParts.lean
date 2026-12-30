import InsetLineSymbol

/-!
# Regrouping the derivative at either end

Each output is a single auxiliary column. All coefficients are included
in its input. The decomposition keeps the contributions at the two
ends separate until the middle has disappeared.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K]
    {n : ℕ} {u : Series} {e : ℝ} {left : Bool}

def insertAt (n : ℕ) (u : Series) (z : Bool) (p q b : Series) : Series →ₗ[ℝ] ℝ :=
  (along n u).comp (joinRight (clip z (middleOf p q u) ⋆ᵣ b))

theorem insertAt_eq (hu : Stops n u) (z : Bool) (p q b f : Series) :
    insertAt n u z p q b f = segment z p q f b u u := along_segment hu _ _ _ _ _ _

theorem seg_scale (hu : Stops n u) (z : Bool) (p q f b : Series) (c : ℝ) :
    segment z p q (c • f) b u u = c * segment z p q f b u u := by
  rw [← insertAt_eq hu,← insertAt_eq hu,map_smul,smul_eq_mul]

namespace SideData
variable (s : SideData I K H) (b : Basis J)

def parts (right : Bool) (k : K) : Substitution :=
  ⟨1, feed s.base s.T k, s.aux.col (!right) k⟩

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

structure Stable (s : SideData I K H) : Prop where
  base : s.base.Stable
  aux : s.aux.Stable

variable {s}

omit [DecidableEq I] in
def Stable.system (h : s.Stable) (hb : b.Stable) (right : Bool) :
    Realization right (s.parts right) b K where
  aux := s.aux
  position := id
  outputs _ := rfl
  stable := h.aux
  inputs _ := Fast.builds (h.base.margin true) _
  solve := mixedInverse s.aux b
  spec := mixed_resolves h.aux hb

variable (s)

def body (left : Bool) (e : ℝ) (z : Bool) (u : Series) (i k : I × J) :=
  segment z (s.base.col true k.1) (b.col false k.2)
    (shocks s.base left e i.1) (b.col false i.2) u u +
  ∑ h, subForm (mixedInverse s.aux b) z s.base b s.aux i.1 i.2 h
    (s.base.col true k.1) (b.col false k.2) (feed s.base s.T h) u u

def lane (left : Bool) (e : ℝ) (z : Bool) (u : Series) (i k : I × J) :=
  body s b left e z u i k - (if z then 0 else 2 * bits b s left u i k)

theorem body_eq (hu : Stops n u) (z : Bool) (i k : I × J) :
    body s b left e z u i k = forward b s left e z u i k + s.later b z u i k +
      s.across b (mixedInverse s.aux b) z u i k := by
  simp only [body,forward,subForm,later,across,Finset.sum_add_distrib,
    ← insertAt_eq hu,short,Pi.add_apply,map_add,drive,map_sum]
  simp only [offset,gram,shiftLeft,Matrix.of_apply]
  abel

omit [DecidableEq I] in
theorem beyond_closed (hu : Stops n u) (D : Joint I J) :
    weigh D (s.across b (mixedInverse s.aux b) true u) =
      innerM ((gram s.base s.aux)ᵀ * effect D (cut s.base b u []))
        (effect (mixedInverse s.aux b-1) (s.Tᵀ * cut s.base b u [])) := by
  rw [s.across_eq b hu,train_closed]

variable [Fintype H] {s}

def contact (s : SideData I K H) (R : Joint K J) (U : Matrix J J ℝ)
    (X : Matrix I J ℝ) (W : Matrix H J ℝ) :=
  innerM (s.route.rear * W * Uᵀ) (effect (R-1) (s.Tᵀ * X))

def fixed (s : SideData I K H) (R : Joint K J)
    (X G : Matrix I J ℝ) (W : Matrix H J ℝ) :=
  innerM G (s.route.front * W) +
  innerM ((gram s.base s.aux)ᵀ * G) (effect (R-1) (s.Tᵀ * X))

theorem Good.open_lane (h : s.Good left e) (hu : Stops n u)
    {U : Matrix J J ℝ} (hs : Uᵀ = U) :
    weigh (tensors s.Y U) (lane s b left e false u) =
      nodes n (value (cut s.full b u) (s.raw left) U) +
      s.contact (mixedInverse s.aux b) U (cut s.base b u []) (cut s.full b u []) := by
  unfold lane
  simp only [body_eq _ _ hu,Bool.false_eq_true,↓reduceIte]
  rw [weigh_sub,weigh_add,weigh_add,weigh_mul,add_sub_right_comm,h.raw_eq b hu hs,
    s.across_eq b hu,s.train_open b hu,h.rear_at b hu]
  rfl

theorem Good.closed_lane (h : s.Good left e) (hu : Stops n u) (D : Joint I J) :
    weigh D (lane s b left e true u) =
      s.fixed (mixedInverse s.aux b) (cut s.base b u []) (effect D (cut s.base b u []))
        (cut s.full b u []) := by
  unfold lane
  simp only [body_eq _ _ hu,↓reduceIte,sub_zero]
  rw [weigh_add,weigh_add,h.forward_eq b hu,use_closed,later_closed,add_zero,
    beyond_closed _ _ hu]
  rfl

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
