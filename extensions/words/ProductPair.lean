import ProductOrbit

/-!
# The mixed pairing for two cuts
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def form (n : ℕ) : Mat n := direction n - D 0 n - (2:ℝ) • 1

def height (t : ℝ) (n : ℕ) : ℝ :=
  (4*n+1) + (4*n+2)*t + ((n:ℝ)+1)*t^2

def step (t : ℝ) (n : ℕ) : Mat n := height t n • 1 - D t n * D t n

def column (t : ℝ) (n m : ℕ) : Cube n → ℝ :=
  step t n ^ m *ᵥ Pi.single (vac n) 1

def Test (n : ℕ) (a b : ℝ) : Prop :=
  ∀ m k : ℕ, 0 ≤ column a n m ⬝ᵥ (form n *ᵥ column b n k)

theorem form_at (a : ℝ) (n : ℕ) :
    form n = (1+a) • direction n - D a n - (2:ℝ) • 1 := by
  rw [form,affine a 0,sub_zero,add_smul,one_smul]
  abel

theorem form_symm (n : ℕ) : (form n)ᵀ = form n := by
  rw [form_at 1,transpose_sub,transpose_sub,transpose_smul,transpose_smul,direction_symm,
    (site zero_lt_one n).dsym,transpose_one]

theorem vacuum {u : Cube n → ℝ} (ha : 0 < a) (hu : Good (D a n) u s) :
    0 < u ⬝ᵥ Pi.single (vac n) 1 := by
  rw [dotProduct_single_one]
  exact hu.pos (site ha n).neg (site ha n).conn _

theorem comparison {u v : Cube n → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : Good (D a n) u s) (hv : Good (D b n) v t)
    (h : Test n a b) : 0 ≤ u ⬝ᵥ (form n *ᵥ v) := by
  have sa := site ha n
  have sb := site hb n
  exact from_columns sa.dsym sa.neg sa.conn sb.dsym sb.neg sb.conn hu hv
    (by simp) (vacuum ha hu) (vacuum hb hv) (height a n) (height b n) (form_symm n) h

theorem overlap {u v : Cube n → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : Good (D a n) u s) (hv : Good (D b n) v t) :
    0 < u ⬝ᵥ v := by
  exact Finset.sum_pos (fun i _ => mul_pos (hu.pos (site ha n).neg (site ha n).conn i)
    (hv.pos (site hb n).neg (site hb n).conn i)) Finset.univ_nonempty

theorem identity {u v : Cube n → ℝ} (ha : 0 < a)
    (hu : Good (D a n) u s) (hv : Good (D b n) v t) :
    (b-a) * (u ⬝ᵥ (form n *ᵥ v)) =
      ((t+2)*(1+a) - (s+2)*(1+b)) * (u ⬝ᵥ v) := by
  have hx := congrArg (fun z => u ⬝ᵥ (z *ᵥ v)) (form_at a n)
  have hy := congrArg (fun z => u ⬝ᵥ (z *ᵥ v)) (form_at b n)
  simp only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    symm_dot (site ha n).dsym u v,hu.eig,smul_dotProduct,hv.eig] at hx hy
  linear_combination (1+b)*hx - (1+a)*hy


end
end Theory.KitaevCut.Products
