import RenewalReaderLinear

/-!
# Reading a product without enumerating its splits

The second state accumulates contributions that have already made
the split. The remaining term takes its split at the last position.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Rep
variable {f g : Series}

def product (a : Rep f) (b : Rep g) : Rep (f ⋆ᵣ g) := by
  let A : Reader :=
    { E := a.A.E × b.A.E
      step := fun c =>
        ((a.A.step c).comp (LinearMap.fst ℝ _ _)).prod
          ((a.A.obs.smulRight (b.A.step c b.z)).coprod (b.A.step c))
      obs := (a.A.obs.smulRight (g [])).coprod b.A.obs }
  let F (z : A.E) := a.A.read z.1 ⋆ᵣ g + b.A.read z.2
  have h (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    change tailAt c (a.A.read z.1 ⋆ᵣ g + b.A.read z.2) =
      a.A.read (a.A.step c z.1) ⋆ᵣ g + b.A.read (a.A.obs z.1 • b.A.step c b.z + b.A.step c z.2)
    rw [tailAt_add,tailAt_mul,Reader.read_nil,Reader.read_head,Reader.read_head,map_add,
      map_smul,← Reader.read_head b.A c b.z,b.spec,add_comm (_ • _),add_assoc]
  refine ⟨A,(a.z,0),(A.identifies F (fun _ => rfl) h _).trans ?_⟩
  change a.A.read a.z ⋆ᵣ g + b.A.read 0 = _
  rw [a.spec,map_zero,add_zero]

def prepend (a : Rep f) (i : Bool) : Rep (put i f) := by
  let A : Reader :=
    { E := ℝ × a.A.E
      step := fun c => (0 : ℝ × a.A.E →ₗ[ℝ] ℝ).prod
        (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (if c = i then a.z else 0)).coprod (a.A.step c))
      obs := a.A.obs.comp (LinearMap.snd ℝ ℝ a.A.E) }
  let F (z : A.E) := z.1 • put i f + a.A.read z.2
  have hn (z : A.E) : F z [] = A.obs z := by
    change z.1 * 0 + a.A.obs z.2 = a.A.obs z.2
    simp
  have h (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    change tailAt c (z.1 • put i f + a.A.read z.2) =
      (0 : ℝ) • put i f + a.A.read (z.1 • (if c = i then a.z else 0) + a.A.step c z.2)
    by_cases he : c = i <;> simp [he,a.spec]
  refine ⟨A,(1,0),(A.identifies F hn h _).trans ?_⟩
  change (1 : ℝ) • put i f + a.A.read 0 = _
  simp

def word : (w : Word) → Rep (letter w)
  | [] => unit
  | c :: w => (word w).prepend c

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
