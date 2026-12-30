import RenewalPeelSplit

/-!
# A disjoint term and a matched pair of ends

The unrestricted term retains a sum over all middles. The second
term is supported on the empty middle, giving a product of just two
coordinates of the center matrix.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer Matrix
noncomputable section

variable {I J : Type} {n : ℕ} {r : ℝ} {u v : Series}

def splitAt (n : ℕ) (r : ℝ) (p : I → Series) (q : J → Series) (u : Series) (x : I × J) :=
  branch n r u (p x.1) (q x.2)

def normal (n : ℕ) (r : ℝ) (p : I → Series) (q : J → Series)
    (u v : Series) (x y : I × J) :=
  nodes n (splitAt n r p q v x * splitAt n r p q u y)

def patch (n : ℕ) (r : ℝ) (p : I → Series) (q : J → Series)
    (u v : Series) (x y : I × J) :=
  splitAt n r p q v x [] * splitAt n r p q u y []

theorem retain_empty (f : Series) : mask closedGate f = f [] • letter [] := by
  funext w
  cases w <;> simp [mask,closedGate,letter,empty]

theorem empty_nodes {f : Series} (hf : Stops n f) (g : Series) :
    nodes n (f * mask closedGate g) = f [] * g [] := by
  rw [← along_eq,retain_empty,map_smul,smul_eq_mul,read_letter hf,_root_.mul_comm]

theorem joint_pair (hu : Stops n u) (hv : Stops n v) (hr : r ≠ 0)
    (p : I → Series) (q : J → Series) (T C : Joint I J) (x y : I × J) :
    (∑ b : Bool, pair r v (((jointPart p q T C (b,x,y)).scaled r).act u)) =
      T x y * normal n r p q u v x y + C x y * patch n r p q u v x y := by
  simp only [Fintype.sum_bool,jointPart,Part.scaled,↓reduceIte,Bool.false_eq_true,
    pair_term hr hu hv,mask_open,empty_nodes (hv.branch _ _ _)]
  exact _root_.add_comm _ _

variable [Fintype I] [Fintype J]

def action (r : ℝ) (p : I → Series) (q : J → Series) (T C : Joint I J) (u : Series) :=
  ∑ k, ((jointPart p q T C k).scaled r).act u

theorem action_pair (hu : Stops n u) (hv : Stops n v) (hr : r ≠ 0)
    (p : I → Series) (q : J → Series) (T C : Joint I J) :
    pair r v (action r p q T C u) =
      ∑ x, ∑ y, (T x y * normal n r p q u v x y + C x y * patch n r p q u v x y) := by
  rw [action,pair_sum_short hv,Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl (fun y _ => joint_pair hu hv hr p q T C x y)

end
end Theory.KitaevCut.Renewal.Ends
