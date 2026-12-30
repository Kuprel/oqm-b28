import RenewalEndBasis

/-!
# The canonical enlarged column

The enlarged index consists of a single empty state and two copies of
the ordinary state space. The root matrix is the horizontal concatenation
of the initial column and the two transitions.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Basis
open Matrix
noncomputable section

abbrev Extra (I : Type) := Unit ⊕ (Bool × I)

variable {I : Type} [Fintype I] [DecidableEq I]

def ports (b : Basis I) : Ports I (Extra I) where
  root := Matrix.of fun i => Sum.elim (b.initial i) (fun a => b.trans a.1 i a.2)
  child := fun c => Matrix.of fun i a => if a = Sum.inr (c,i) then 1 else 0

def enlarged (b : Basis I) (left : Bool) : Extra I → Series :=
  Sum.elim (fun _ => empty) (fun a =>
    if left then b.col left a.2 ⋆ᵣ letter [a.1] else letter [a.1] ⋆ᵣ b.col left a.2)

def side (b : Basis I) (left : Bool) : Side I (Extra I) where
  ports := b.ports
  col := b.col left
  large := b.enlarged left
  tag := b.tag
  vac := b.read
  drop := 1 - b.initial * b.read
  bit := b.trans

theorem root_apply (b : Basis I) (v : Extra I → Series) (i : I) (w : Word) :
    rows b.ports.root v i w = b.initial i () * v (Sum.inl ()) w +
      ∑ c : Bool, ∑ j, b.trans c i j * v (Sum.inr (c,j)) w := by
  simp only [rows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_unique,ports,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]

theorem center_col (b : Basis I) (left : Bool) :
    rows b.ports.root (b.enlarged left) = b.col left := by
  funext i w
  rw [root_apply]
  cases left with
  | false =>
    cases w with
    | nil => simp [enlarged,col,order,run,letter,empty]
    | cons c w =>
      cases c <;> simp [enlarged,col,order,letter,put,empty,run,Matrix.mul_apply]
  | true =>
    induction w using List.reverseRecOn with
    | nil => simp [enlarged,col,order,run,letter,empty]
    | append_singleton w c _ =>
      have he : empty (w ++ [c]) = 0 := by cases w <;> rfl
      cases c <;> simp [enlarged,letter,append_bit,col,order,run,Matrix.mul_apply,he]

theorem encode (b : Basis I) (left : Bool) :
    Encodes b.ports (b.col left) (b.enlarged left) left := by
  refine ⟨b.center_col left,?_⟩
  intro c i
  simp only [rows,ports,Matrix.of_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,enlarged,Sum.elim_inr]

theorem relation {b : Basis I} (h : b.Valid) (left : Bool) :
    (b.side left).drop * b.ports.root =
      b.trans false * b.ports.child false + b.trans true * b.ports.child true := by
  have he : b.read * b.ports.root =
      Matrix.of (fun _ a => Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) a) := by
    ext i j
    rcases j with _|⟨c,k⟩
    · change (b.read * b.initial) _ _ = 1
      rw [h.start]
      rfl
    · change (b.read * b.trans c) i k = 0
      rw [h.step]
      rfl
  simp only [side,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,he]
  ext i j
  rcases j with _|⟨_|_,k⟩ <;>
    simp [Matrix.mul_apply,ports]

theorem sound {b : Basis I} (h : b.Valid) (left : Bool) :
    Sound (b.side left) left :=
  ⟨h.read_col left,h.pure left,b.encode left,relation h left⟩

end
end Theory.KitaevCut.Renewal.Ends.Basis
