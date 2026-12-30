import RenewalDerivativeTests

/-!
# Two finite quadratic forms on split coordinates

The first form is summed over all choices of the middle word. The
second is used just once, on the empty middle and its two one-bit
extensions. Neither list of monomials depends on the input length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

abbrev Column := Series × Series
abbrev SlotColumn := Option Bool × Column
abbrev Quad (M : Type) := (M × M) →₀ ℝ
abbrev Expr := Quad Column × Quad SlotColumn

def atQuad {M : Type} (f : M → ℝ) : Quad M →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun k => f k.1 * f k.2)

def readOpen (u : Series) (w : Word) (c : Column) := middleOf c.1 c.2 u w

def readSlot (u : Series) (c : SlotColumn) := nearby u c.1 c.2.1 c.2.2

def evaluate (n : ℕ) (u : Series) : Expr →ₗ[ℝ] ℝ where
  toFun P := nodes n (fun w => atQuad (readOpen u w) P.1) + atQuad (readSlot u) P.2
  map_add' P Q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    rw [show (fun w => atQuad (readOpen u w) P.1 + atQuad (readOpen u w) Q.1) =
      (fun w => atQuad (readOpen u w) P.1) + (fun w => atQuad (readOpen u w) Q.1) from rfl,
      nodes_add]
    abel
  map_smul' c P := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
    rw [show (fun w => c • atQuad (readOpen u w) P.1) =
      c • (fun w => atQuad (readOpen u w) P.1) from rfl,nodes_smul]
    simp only [smul_eq_mul,_root_.mul_add]

def openMono (p q a b : Series) : Expr :=
  (Finsupp.single ((p,q),(a,b)) 1,0)

def fixedMono (i j : Option Bool) (p q a b : Series) : Expr :=
  (0,Finsupp.single ((i,p,q),(j,a,b)) 1)

def mono (z : Bool) (p q a b : Series) : Expr :=
  if z then fixedMono none none p q a b else openMono p q a b

variable {n : ℕ} {u : Series}

theorem at_single {M : Type} (f : M → ℝ) (i j : M) :
    atQuad f (Finsupp.single (i,j) 1) = f i * f j := by
  rw [atQuad,Finsupp.linearCombination_single,one_smul]

theorem open_mono (hu : Stops n u) (p q a b : Series) :
    evaluate n u (openMono p q a b) = segment false p q a b u u := by
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,openMono,at_single,map_zero,add_zero,
    segment,clip_false,along_one (hu.middleOf p q)]
  rfl

theorem fixed_mono (n : ℕ) (u : Series) (i j : Option Bool) (p q a b : Series) :
    evaluate n u (fixedMono i j p q a b) = nearby u i p q * nearby u j a b := by
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,fixedMono,at_single,map_zero,node_sum,
    Finset.sum_const_zero,zero_add,readSlot]

theorem mono_value (hu : Stops n u) (z : Bool) (p q a b : Series) :
    evaluate n u (mono z p q a b) = segment z p q a b u u := by
  cases z
  · exact open_mono hu p q a b
  · rw [mono,ite_eq_left rfl,fixed_mono,segment_closed]
    rfl

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
