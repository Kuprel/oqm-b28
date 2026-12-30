import InsetArchTest

/-!
# Reading submatrices of a long transition
-/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Arch
open Board Metal Ends Ends.Line Ends.Line.Rim Matrix
noncomputable section

theorem choose_near {I J : Type} [Fintype I] [Fintype J] {p : Frame I} {q : Frame J}
    {u : ℕ} {A B : Board} {X Y : Matrix I J ℝ} {a : ℝ} (d : Bool)
    (h : Near p q A u X a) (g : Near p q B u Y a) :
    Near p q (if d then A else B) u (if d then X else Y) a := by
  cases d; exact g; exact h

variable (x : Arch)

abbrev small := Frame.ord x.n
abbrev aux := Rotor.layout x.m
abbrev big := x.small.high x.aux x.a.left
abbrev model := x.a.spec x.n x.m
abbrev R : Chart (Fin x.n) (Rotor.Keys x.m) (High x.a.left (Fin x.n) (Rotor.Keys x.m)) :=
  Rim.route x.a.left
abbrev rate := Iron.scale * 100000

theorem selector :
    Near x.small x.big (colsPad 0 x.n (diag scale)) scale x.R.low 0 := by
  have hp := (Near.identity x.small scale_pos).put_cols
    (x.small.loc_low x.aux x.a.left) le_rfl
  rw [Matrix.one_mul] at hp
  exact hp

variable {x}
namespace Ready
variable (h : x.Ready)
include h

theorem seed :
    Near x.big Frame.single x.start scale x.model.launch (1/2^150) := by
  have hz := (Near.blank x.small Frame.single scale_pos).widen
    (by norm_num : (0:ℝ) ≤ 1/2^150)
  exact Near.stack x.a.left (h.low.seed.widen (by norm_num)) hz hz h.Ub hz hz h.Vb

theorem A (d : Bool) :
    Near x.small x.small (x.byA d) scale (x.model.a.trans d) (1/2^223) := h.low.trans d

theorem base (d : Bool) :
    Near x.small x.big (colsPad 0 x.n (x.byA d)) scale
      (x.model.a.trans d * x.R.low) (1/2^223) :=
  (h.A d).put_cols (x.small.loc_low x.aux x.a.left) (by norm_num)

theorem rear (d : Bool) :
    Near x.aux x.big (x.rear d) scale
      (x.model.b.trans d * x.R.rear + (x.model.V * x.model.a.trans d) * x.R.low)
      (1/2^149) := by
  have hm := (h.aux.trans d).put_cols (x.small.loc_rear x.aux x.a.left) (by norm_num)
  have hv := (h.VA d).put_cols (x.small.loc_low x.aux x.a.left) (by norm_num)
  exact (hm.add hv).widen (by norm_num)

theorem mask :
    Near x.small x.big x.mask scale x.model.mask (1/2^215) := by
  have ha (d e : Bool) := (h.A d).put_cols (x.small.loc_ap x.aux x.a.left e) (by norm_num)
  simp only [Arch.mask,model,Rotor.spec,Spec.mask]
  apply choose_near
  · exact (ha false false).widen (b := 1/2^215) (by norm_num)
  · exact ((ha true false).add (ha false true)).widen (b := 1/2^215) (by norm_num)

end Ready
end
end Theory.KitaevCut.Inset.Machine.Iron.Arch
