import RenewalFormTarget

/-!
# The three blocks of the finite correction

Expand a bilinear correction on coordinate vectors. The order of the
two slots matters until the final evaluation on a single input.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Key (I J : Type) := Option Bool × I × J

def basisAt (k : Key I J) : Triple I J :=
  fun t => Matrix.of fun i j => if k = (t,i,j) then 1 else 0

def sectionAt (a : Basis I) (b : Basis J) (u : Series) : Triple I J :=
  fun t => Matrix.of fun i j => nearby u t (a.col true i) (b.col false j)

def varAt (a : Basis I) (b : Basis J) (k : Key I J) : Scalar :=
  oneSlot k.1 (a.col true k.2.1) (b.col false k.2.2)

theorem recover (a : Basis I) (b : Basis J) (u : Series) :
    (∑ k, valueAt u (varAt a b k) • basisAt k) = sectionAt a b u := by
  funext t
  ext i j
  simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
    basisAt,of_apply]
  rw [Finset.sum_eq_single (t,i,j)]
  · simp [varAt,one_slot,sectionAt]
  · intro k _ hk
    simp [hk]
  · simp

def correction (a : Basis I) (b : Basis J) (D : Form I J) : Expr :=
  ∑ k : Key I J, ∑ l : Key I J, D (basisAt k) (basisAt l) • times (varAt a b k) (varAt a b l)

theorem corr_eval (n : ℕ) (a : Basis I) (b : Basis J) (D : Form I J) (u : Series) :
    evaluate n u (correction a b D) = D (sectionAt a b u) (sectionAt a b u) := by
  rw [← recover,LinearMap.map_sum₂,correction,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,LinearMap.smul_apply,map_sum,map_sum,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,times_eval]
  ring

variable {u : Series} {n : ℕ}

theorem section_eq (hu : Stops n u) (a : Basis I) (b : Basis J) :
    sectionAt a b u =
    let X := states (a.side true) (b.side false) n u
    triple (X []) (X [false]) (X [true]) := by
  rw [← cut_states hu]
  funext t
  rcases t with _|(_|_) <;> rfl

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
