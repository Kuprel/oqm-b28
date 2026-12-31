import PrefixPythagoras

/-!
# Finite witnesses for a positive signed derivative
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def mean (t : ℝ) (u : Vec n) (i : ℕ) := u ⬝ᵥ part t u i

def weight (t : ℝ) (u : Vec n) (i : ℕ) (h z : ℝ) :=
  2*z*(mean t u i + h*bond t u i) - z^2*level t u i

def Witness (t : ℝ) (u : Vec n) : Prop :=
  ∃ (h : ℝ) (f : ℕ → ℝ), 0 < h ∧
    1 + (n+1:ℝ)*h^2 < ∑ i ∈ range (n+1), weight t u i h (f i)

variable {u : Vec n}

theorem expand (hu : Good (D t n) u 0) (i : ℕ) (h z : ℝ) :
    2*(u ⬝ᵥ plane t u i (-h) z) - plane t u i (-h) z ⬝ᵥ plane t u i (-h) z =
      weight t u i h z - 2*h*(u ⬝ᵥ axis u i) - h^2 := by
  simp only [plane,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,axis_unit hu,weight,mean,level,bond]
  rw [dotProduct_comm (part t u i) (axis u i)]
  ring

theorem bound (ht : 0 < t) (hu : Good (D t n) u 0) (h : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), weight t u i h (f i)) ≤
      1 + (n+1:ℝ)*h^2 + 2*h*(u ⬝ᵥ (direction n *ᵥ u)) := by
  have hb := bessel ht hu (fun _ => -h) f (fun i => plane t u i (-h) (f i)) (fun _ => rfl)
  simp only [expand hu,sum_sub_distrib,← mul_sum,signal,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hb
  linarith only [hb]

theorem Witness.positive (ht : 0 < t) (hu : Good (D t n) u 0) (hw : Witness t u) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  obtain ⟨h,f,hh,hf⟩ := hw
  exact pos_of_mul_pos_right (by linarith only [hf,bound ht hu h f] :
    0 < 2*h*(u ⬝ᵥ (direction n *ᵥ u))) (by positivity)

theorem single_of_witness
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ M : ℕ, ∃ n ≥ M, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      ∀ u, Good (D t n) u 0 → Witness t u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_root_direction hp
  intro M
  obtain ⟨n,hM,hn⟩ := test M
  refine ⟨n,hM,?_⟩
  intro t ht u hu
  exact (hn t ht u hu).positive (lt_trans (firstRoot_least n).1.1 ht.1) hu

end
end Theory.KitaevCut.Prefix
