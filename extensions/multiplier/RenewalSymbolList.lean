import RenewalTermPair

/-!
# A finite list of multiplier terms

A permutation interchanging the input columns with the output columns
gives symmetry in the weighted pairing. The same projection is used at
the input and output.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer
noncomputable section

structure Part where
  coeff : ℝ
  middle : Word → Bool
  inputL : Series
  inputR : Series
  outputL : Series
  outputR : Series

def Part.swap (z : Part) : Part :=
  ⟨z.coeff,z.middle,z.outputL,z.outputR,z.inputL,z.inputR⟩

def Part.scaled (z : Part) (r : ℝ) :=
  term r z.coeff z.middle z.inputL z.inputR z.outputL z.outputR

variable {K : Type} [Fintype K] {r : ℝ} {n : ℕ} {u v : Series}

def operator (r : ℝ) (m : Word → Bool) (z : K → Part) : Transfer.Symbol :=
  ⟨Fintype.card K,fun k => (z ((Fintype.equivFin K).symm k)).scaled r,m,m⟩

theorem act_sum (r : ℝ) (m : Word → Bool) (z : K → Part) (u : Series) :
    (operator r m z).act u = mask m (∑ k, ((z k).scaled r).act (mask m u)) := by
  have he := (Fintype.equivFin K).symm.sum_comp (fun k => ((z k).scaled r).act (mask m u))
  exact congrArg (mask m) he

theorem decay_list {z : K → Part} (h : ∀ k, ((z k).scaled r).Decay r) (m : Word → Bool) :
    (operator r m z).Decay r := fun _ => h _

theorem pair_list (hv : Stops n v) (r : ℝ) (m : Word → Bool) (z : K → Part)
    (u : Series) :
    pair r v ((operator r m z).act u) =
      ∑ k, pair r (mask m v) (((z k).scaled r).act (mask m u)) := by
  rw [act_sum,← pair_mask,pair_sum_short (hv.masked m)]

theorem symmetric_list (hr : r ≠ 0) {z : K → Part}
    (e : K ≃ K) (he : ∀ k, z (e k) = (z k).swap) (m : Word → Bool) :
    Transfer.Symmetric r (operator r m z).act := by
  intro j u v hu hv
  rw [pair_comm,pair_list (n := depth j) hv,pair_list (n := depth j) hu]
  apply Fintype.sum_equiv e
  intro k
  rw [he]
  exact pair_term_swap hr (Stops.masked (n := depth j) hu m)
    (Stops.masked (n := depth j) hv m) _ _ _ _ _ _

def openGate : Word → Bool := fun _ => true
def cutGate : Word → Bool := fun w => !w.isEmpty
def closedGate : Word → Bool := fun w => w.isEmpty

theorem mask_open (u : Series) : mask openGate u = u := by
  funext w
  simp [mask,openGate]

theorem mask_cut (hu : u [] = 0) : mask cutGate u = u := by
  funext w
  cases w <;> simp [mask,cutGate,hu]

end
end Theory.KitaevCut.Renewal.Ends
