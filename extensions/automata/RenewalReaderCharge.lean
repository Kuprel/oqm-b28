import RenewalReaderMirror

/-!
# One charge insertion

The three states record the charge, the first-letter toggle and a
plain read. The minus signs on a one account for the preceding parity.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Reader

def marked (A : Reader) (e : ℝ) : Reader :=
  let p := LinearMap.fst ℝ A.E (A.E × A.E)
  let q := (LinearMap.fst ℝ A.E A.E).comp (LinearMap.snd ℝ A.E (A.E × A.E))
  let r := (LinearMap.snd ℝ A.E A.E).comp (LinearMap.snd ℝ A.E (A.E × A.E))
  { E := A.E × A.E × A.E
    step := fun c =>
      let U := (A.step c).comp p
      let V := (A.step (!c)).comp (e • p + q) + (A.step c).comp r
      if c then (-U).prod (((-2 : ℝ) • U).prod V)
      else U.prod ((0 : A.E × A.E × A.E →ₗ[ℝ] A.E).prod V)
    obs := A.obs.comp r }

def chargeRead (A : Reader) (e : ℝ) (z : A.E × A.E × A.E) : Series :=
  charge e (A.read z.1) + toggle (A.read z.2.1) + A.read z.2.2

theorem marked_head (A : Reader) (e : ℝ) (c : Bool) (z : A.E × A.E × A.E) :
    tailAt c (A.chargeRead e z) = A.chargeRead e ((A.marked e).step c z) := by
  rcases z with ⟨u,v,w⟩
  cases c
  · change tailAt false (A.chargeRead e (u,v,w)) =
      A.chargeRead e (A.step false u,0,A.step true (e • u + v) + A.step false w)
    simp only [chargeRead,tailAt_add,tailAt_charge0,tailAt_toggle0,read_head,map_add,
      map_smul,map_zero,toggle_zero]
    abel
  · change tailAt true (A.chargeRead e (u,v,w)) =
      A.chargeRead e (-A.step true u,(-2 : ℝ) • A.step true u,
        A.step false (e • u + v) + A.step true w)
    rw [show -A.step true u = (-1 : ℝ) • A.step true u by simp]
    simp only [chargeRead,tailAt_add,tailAt_charge1,tailAt_toggle1,read_head,map_add,
      map_smul,toggle_smul,charge_smul]
    simp only [neg_smul,one_smul]
    abel

theorem marked_output (A : Reader) (e : ℝ) (z : A.E × A.E × A.E) :
    (A.marked e).read z = A.chargeRead e z := by
  apply (A.marked e).identifies (A.chargeRead e) _ (A.marked_head e)
  intro v
  change ((charge e (A.read v.1)) [] + toggle (A.read v.2.1) []) + A.obs v.2.2 = A.obs v.2.2
  simp

end Reader

namespace Rep
variable {f : Series}

def charged (a : Rep f) (e : ℝ) : Rep (charge e f) :=
  ⟨a.A.marked e,(a.z,0,0),by rw [Reader.marked_output]; simp [Reader.chargeRead,a.spec]⟩

def positive (a : Rep f) (e : ℝ) : Rep (plus e f) := (a.charged e).combine (a.flip.scale 2)

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
