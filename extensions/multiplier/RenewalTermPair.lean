import RenewalWeightedSplit

/-!
# One multiplier term as a pairing of two split columns
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer
noncomputable section

variable {r : ℝ} {n : ℕ} {u v : Series}

def branch (n : ℕ) (r : ℝ) (u p q : Series) : Series :=
  fun w => along n (coord r u) (p ⋆ᵣ letter w ⋆ᵣ q)

def term (r c : ℝ) (m : Word → Bool) (p q a b : Series) : Term :=
  ⟨c,coord r p,reflected (coord r q),coord r⁻¹ a,coord r⁻¹ b,m⟩

theorem branch_split (hu : Stops n u) (r : ℝ) (p q : Series) :
    branch n r u p q = peel true (reflected q) (peel false p (coord r u)) := by
  funext w
  exact read_split (weighted_stop hu r) _ _ w

theorem pair_term (hr : r ≠ 0) (hu : Stops n u) (hv : Stops n v)
    (c : ℝ) (m : Word → Bool) (p q a b : Series) :
    pair r v ((term r c m p q a b).act u) =
    c * nodes n (branch n r v a b * mask m (branch n r u p q)) := by
  have h1 : coord r (ends r p q u) = branch n r u p q := funext (ends_eq hu r p q)
  change pair r v (c • (coord r⁻¹ a ⋆ᵣ mask m (ends r p q u) ⋆ᵣ coord r⁻¹ b)) = _
  rw [pair_scale,pair_along hv,coord_cat,coord_cat,coord_cancel hr,coord_cancel hr,
    coord_mask,h1,adjoint_left (weighted_stop hv r),
    adjoint_right ((weighted_stop hv r).peeling _ _),branch_split hv,along_eq]

theorem pair_term_swap (hr : r ≠ 0) (hu : Stops n u) (hv : Stops n v)
    (c : ℝ) (m : Word → Bool) (p q a b : Series) :
    pair r v ((term r c m p q a b).act u) =
    pair r u ((term r c m a b p q).act v) := by
  rw [pair_term hr hu hv,pair_term hr hv hu]
  congr 2
  funext w
  by_cases hw : m w <;> simp [mask,hw,_root_.mul_comm]

theorem Stops.masked (hu : Stops n u) (m : Word → Bool) : Stops n (mask m u) := by
  intro w hw
  simp [mask,hu w hw]

theorem pair_mask (r : ℝ) (m : Word → Bool) (u v : Series) :
    pair r (mask m u) v = pair r u (mask m v) := by
  apply tsum_congr
  intro w
  by_cases hw : m w <;> simp [coord,mask,hw]

theorem pair_add_short (hu : Stops n u) (r : ℝ) (f g : Series) :
    pair r u (f+g) = pair r u f + pair r u g := by
  have hfg : coord r (f+g) = coord r f + coord r g := by
    funext w
    simp [coord,_root_.mul_add]
  rw [pair_along hu,pair_along hu,pair_along hu,hfg,map_add]

theorem pair_sum_short (hu : Stops n u) (r : ℝ) {I : Type} (S : Finset I)
    (f : I → Series) : pair r u (∑ i ∈ S, f i) = ∑ i ∈ S, pair r u (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair,coord]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,pair_add_short hu,ih]

end
end Theory.KitaevCut.Renewal.Ends
