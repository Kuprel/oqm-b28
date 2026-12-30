import InsetLineDrive

/-!
# The augmented coordinates

The six projections record the original series, their two extensions by
one letter, the charge with its short correlations, the masked extensions,
and the long correlations. The zero extension of the mask is needed only
on the left.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

structure Chart (I K H : Type) where
  low : Matrix I H ℝ
  ap : Bool → Matrix I H ℝ
  front : Matrix I H ℝ
  edge : Bool → Matrix I H ℝ
  rear : Matrix K H ℝ

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]

def band (a : Basis I) (left : Bool) (i : I) :=
  if left then lowEnd (a.col true i) else flip (a.col true i)

def rim (a : Basis I) (left d : Bool) := fun i => band a left i ⋆ᵣ letter [d]

theorem band_eq (a : Basis I) (left : Bool) (w : Word) :
    vec (band a left) w = if left then masked a w else turned a w := by
  cases left
  · exact turn_at a w
  · change vec (a.col true) w - vec (fun i => mark (a.col true i)) w = masked a w
    rw [mask_at,sub_sub_cancel]

theorem rim_empty (a : Basis I) (left k : Bool) : vec (rim a left k) [] = 0 := by
  funext i
  simp [vec,rim,mul_nil,letter_apply]

theorem rim_next (a : Basis I) (left k d : Bool) (w : Word) :
    vec (rim a left k) (w ++ [d]) =
      if d = k then (if left then masked a w else turned a w) else 0 := by
  rw [← band_eq]
  funext i
  simp only [vec,rim,indicator]
  split <;> rfl

structure SideData (I K H : Type) where
  base : Basis I
  aux : Basis K
  full : Basis H
  route : Chart I K H
  T : Matrix I K ℝ
  Y : Matrix I I ℝ

namespace SideData

variable (s : SideData I K H)

def trim0 (x : H → ℝ) := s.base.trans false *ᵥ (s.route.ap false *ᵥ x)

def swap0 (x : H → ℝ) :=
  s.base.trans true *ᵥ (s.route.ap false *ᵥ x) +
  s.base.trans false *ᵥ (s.route.ap true *ᵥ x)

def mu := gram s.base s.aux * s.Tᵀ

def coeff := (gram s.base s.aux)ᵀ * s.Y

structure Start : Prop where
  low : s.route.low *ᵥ s.full.seed = s.base.seed
  ap (d : Bool) : s.route.ap d *ᵥ s.full.seed = 0
  front : s.route.front *ᵥ s.full.seed = s.mu *ᵥ s.base.seed
  edge (k : Bool) : s.route.edge k *ᵥ s.full.seed = 0
  rear : s.route.rear *ᵥ s.full.seed = s.coeff *ᵥ s.base.seed

structure Update (left : Bool) (e : ℝ) (x : H → ℝ) (d : Bool) : Prop where
  low : s.route.low *ᵥ (s.full.trans d *ᵥ x) = s.base.trans d *ᵥ (s.route.low *ᵥ x)
  ap (k : Bool) : s.route.ap k *ᵥ (s.full.trans d *ᵥ x) =
    if d = k then s.route.low *ᵥ x else 0
  front : s.route.front *ᵥ (s.full.trans d *ᵥ x) =
    s.base.trans d *ᵥ (s.route.front *ᵥ x) +
    s.mu *ᵥ (s.base.trans d *ᵥ (s.route.low *ᵥ x)) +
    forcing s.base left e d (s.route.low *ᵥ x) (s.trim0 x) (s.swap0 x)
  edge (k : Bool) (h : left ∨ k) : s.route.edge k *ᵥ (s.full.trans d *ᵥ x) =
    if d = k then (if left then s.trim0 x else s.swap0 x) else 0
  rear : s.route.rear *ᵥ (s.full.trans d *ᵥ x) =
    s.aux.trans d *ᵥ (s.route.rear *ᵥ x) +
    s.coeff *ᵥ (s.base.trans d *ᵥ (s.route.low *ᵥ x))

structure Good (left : Bool) (e : ℝ) : Prop where
  small : s.base.Valid
  large : s.full.Valid
  first : s.Start
  move (x : H → ℝ) (d : Bool) : s.Update left e x d

variable [DecidableEq I] [DecidableEq K]

structure Fits (left : Bool) (e : ℝ) (w : Word) : Prop where
  low : s.route.low *ᵥ vec (s.full.col true) w = vec (s.base.col true) w
  ap (d : Bool) : s.route.ap d *ᵥ vec (s.full.col true) w = vec (ext s.base d) w
  front : s.route.front *ᵥ vec (s.full.col true) w = vec (short s.base s.aux s.T left e) w
  edge (k : Bool) (h : left ∨ k) :
    s.route.edge k *ᵥ vec (s.full.col true) w = vec (rim s.base left k) w
  rear : s.route.rear *ᵥ vec (s.full.col true) w = vec (extra s.base s.aux s.Y) w

variable {s} {left : Bool} {e : ℝ} {w : Word}

theorem Fits.start (h : s.Start) : s.Fits left e [] := by
  refine ⟨h.low,fun d => ?_,?_,fun k _ => ?_,?_⟩
  · rw [ext_empty]
    exact h.ap d
  · rw [short_start]
    exact h.front
  · rw [rim_empty]
    exact h.edge k
  · rw [extra_start]
    exact h.rear

theorem Fits.move (h : s.Fits left e w) (ha : s.base.Valid)
    (d : Bool) (hx : s.Update left e (vec (s.full.col true) w) d) :
    s.Fits left e (w ++ [d]) := by
  have m : s.trim0 (vec (s.full.col true) w) = masked s.base w := by
    rw [trim0,h.ap,masked]
  have t : s.swap0 (vec (s.full.col true) w) = turned s.base w := by
    rw [swap0,h.ap,h.ap,turned]
  constructor
  · rw [track,track,hx.low,h.low]
  · intro k
    rw [track,hx.ap,h.low,ext_at]
  · rw [track,hx.front,h.front,h.low,m,t,short_next _ _ _ ha,mu]
  · intro k hk
    rw [track,hx.edge k hk,m,t,rim_next]
  · rw [track,hx.rear,h.rear,h.low,extra_next,coeff]

theorem Good.fits (h : s.Good left e) (w : Word) : s.Fits left e w := by
  induction w using List.reverseRecOn with
  | nil => exact Fits.start h.first
  | append_singleton w d ih => exact ih.move h.small d (h.move _ d)

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
