import PrefixControl

/-!
# Splitting the signed charge and a vector at the first bit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def pair (x y : Vec n) : Vec (n+1) := Sum.elim x y

@[simp] theorem keep_pair (x y : Vec n) : kept (pair x y) = x := rfl
@[simp] theorem add_pair (x y : Vec n) : added (pair x y) = y := rfl

theorem halves_eq {x y : Vec (n+1)} (h : kept x = kept y) (g : added x = added y) :
    x = y := by
  funext z
  cases z with
  | inl z => exact congrFun h z
  | inr z => exact congrFun g z

theorem pair_dot (x y : Vec (n+1)) :
    x ⬝ᵥ y = kept x ⬝ᵥ kept y + added x ⬝ᵥ added y := dot_sum x y

@[simp] theorem keep_add (x y : Vec (n+1)) : kept (x+y) = kept x + kept y := rfl
@[simp] theorem add_add (x y : Vec (n+1)) : added (x+y) = added x + added y := rfl
@[simp] theorem keep_neg (x : Vec (n+1)) : kept (-x) = -kept x := rfl
@[simp] theorem add_neg (x : Vec (n+1)) : added (-x) = -added x := rfl
@[simp] theorem keep_sub (x y : Vec (n+1)) : kept (x-y) = kept x - kept y := rfl
@[simp] theorem add_sub (x y : Vec (n+1)) : added (x-y) = added x - added y := rfl
@[simp] theorem keep_scale (x : Vec (n+1)) (t : ℝ) : kept (t • x) = t • kept x := rfl
@[simp] theorem add_scale (x : Vec (n+1)) (t : ℝ) : added (t • x) = t • added x := rfl

@[simp] theorem keep_T (x : Vec (n+1)) : kept (T (n+1) *ᵥ x) = added x :=
  funext (T_inl n x)

@[simp] theorem add_T (x : Vec (n+1)) : added (T (n+1) *ᵥ x) = kept x :=
  funext (T_inr n x)

@[simp] theorem keep_L (x : Vec (n+1)) : kept (L (n+1) *ᵥ x) = L n *ᵥ kept x := by
  funext j
  refine (congrFun (fromBlocks_mulVec (L n) 0 0 (-(L n)) x) (Sum.inl j)).trans ?_
  simp only [Sum.elim_inl,zero_mulVec,add_zero];rfl

@[simp] theorem add_L (x : Vec (n+1)) : added (L (n+1) *ᵥ x) = -(L n *ᵥ added x) := by
  funext j
  refine (congrFun (fromBlocks_mulVec (L n) 0 0 (-(L n)) x) (Sum.inr j)).trans ?_
  simp only [Sum.elim_inr,zero_mulVec,neg_mulVec,zero_add];rfl

theorem apply_pair {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Sq ι) (r : ℝ)
    (x : ι ⊕ ι → ℝ) :
    P r 1 A B *ᵥ x = Sum.elim (A *ᵥ (x ∘ Sum.inl) + r • (x ∘ Sum.inr))
      (r • (x ∘ Sum.inl) - A *ᵥ (x ∘ Sum.inr) - (2:ℝ) • (B *ᵥ (x ∘ Sum.inr))) := by
  rw [P,fromBlocks_mulVec]
  simp only [smul_mulVec,one_mulVec,sub_mulVec,neg_mulVec,one_mul]
  congr 1
  module

@[simp] theorem keep_D (x : Vec (n+1)) (t : ℝ) :
    kept (D t (n+1) *ᵥ x) = D t n *ᵥ kept x + t • added x :=
  congrArg (fun w => w ∘ Sum.inl) (apply_pair (D t n) (T n) t x)

@[simp] theorem add_D (x : Vec (n+1)) (t : ℝ) :
    added (D t (n+1) *ᵥ x) = t • kept x - D t n *ᵥ added x - (2:ℝ) • (T n *ᵥ added x) :=
  congrArg (fun w => w ∘ Sum.inr) (apply_pair (D t n) (T n) t x)

end
end Theory.KitaevCut.Walsh
