import RenewalEndCheck

/-!
# Coordinates for the two parity restrictions

Use one finite coordinate for each allowed entry of the three matrices.
A possibly nonsymmetric bilinear expression can be checked using the
symmetric part of its matrix on these coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section

abbrev Triple (I J : Type) := Option Bool → Matrix I J ℝ
abbrev Form (I J : Type) := Triple I J →ₗ[ℝ] Triple I J →ₗ[ℝ] ℝ

variable {I J : Type}

def triple (x y z : Matrix I J ℝ) : Triple I J
  | none => x
  | some false => y
  | some true => z

def allowed (σ : I → ℝ) (τ : J → ℝ) (s : ℝ) (k : Option Bool × I × J) :=
  σ k.2.1 * τ k.2.2 = if k.1 = some true then -s else s

abbrev Entry (σ : I → ℝ) (τ : J → ℝ) (s : ℝ) := {k // allowed σ τ s k}

variable {σ : I → ℝ} {τ : J → ℝ} {s : ℝ}
variable [Fintype I] [Fintype J]

instance entryFintype : Fintype (Entry σ τ s) := by
  classical
  unfold Entry
  exact Subtype.fintype _

def atom (k : Entry σ τ s) : Triple I J := by
  classical
  exact fun l => Matrix.of (fun i j => if k.val = (l,i,j) then 1 else 0)

def pick (X : Triple I J) (k : Entry σ τ s) : ℝ :=
  X k.val.1 k.val.2.1 k.val.2.2

theorem rebuild (X : Triple I J)
    (h : ∀ l i j, X l i j ≠ 0 → allowed σ τ s (l,i,j)) :
    (∑ k : Entry σ τ s, pick X k • atom k) = X := by
  classical
  funext l
  ext i j
  simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,atom,of_apply]
  by_cases ht : allowed σ τ s (l,i,j)
  · let k : Entry σ τ s := ⟨(l,i,j),ht⟩
    rw [Finset.sum_eq_single k]
    · simp [k,pick]
    · intro m _ hm
      have hn : m.val ≠ (l,i,j) := fun h => hm (Subtype.ext h)
      simp [hn]
    · simp
  · rw [not_ne_iff.mp (mt (h l i j) ht)]
    apply Finset.sum_eq_zero
    intro k _
    have hn : k.val ≠ (l,i,j) := fun he => ht (he ▸ k.property)
    simp [hn]

def table (σ : I → ℝ) (τ : J → ℝ) (s : ℝ) (H : Form I J) :
    Matrix (Entry σ τ s) (Entry σ τ s) ℝ :=
  Matrix.of fun i j => H (atom i) (atom j)

theorem expand_table (H : Form I J) (v : Entry σ τ s → ℝ) :
    H (∑ i, v i • atom i) (∑ j, v j • atom j) = v ⬝ᵥ (table σ τ s H *ᵥ v) := by
  rw [LinearMap.map_sum₂]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,map_sum]
  apply congrArg (v i * ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,_root_.mul_comm]
  rfl

def positiveTable (σ : I → ℝ) (τ : J → ℝ) (s : ℝ) (H : Form I J) :=
  (table σ τ s H + (table σ τ s H)ᵀ).PosSemidef

theorem positiveTable.apply {H : Form I J} (ht : positiveTable σ τ s H)
    {x y z : Matrix I J ℝ} (hx : Sector σ τ s x) (hy : Sector σ τ s y)
    (hz : Sector σ τ (-s) z) : 0 ≤ H (triple x y z) (triple x y z) := by
  have hv : ∀ l i j, triple x y z l i j ≠ 0 → allowed σ τ s (l,i,j) := by
    rintro (_ | (_|_)) i j
    · exact hx i j
    · exact hy i j
    · exact hz i j
  let v : Entry σ τ s → ℝ := pick (triple x y z)
  have he := expand_table H v
  unfold v at he
  rw [rebuild _ hv] at he
  unfold positiveTable at ht
  have hp := ht.dotProduct_mulVec_nonneg v
  rw [star_trivial,add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm v (v ᵥ* _),
    ← dotProduct_mulVec] at hp
  rw [he]
  unfold v at hp
  linarith only [hp]

end
end Theory.KitaevCut.Renewal.Ends
