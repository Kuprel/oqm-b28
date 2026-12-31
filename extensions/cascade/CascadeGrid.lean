import CascadeCharge

/-!
# A rational grid on the coupling interval
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

def point (n i : ℕ) := ((i:ℝ)+1) / ((n:ℝ)+1)

def clip (n : ℕ) (x r : ℝ) (i : ℕ) := min r (max x ((i:ℝ)/((n:ℝ)+1)))

theorem grid_ends (hx : 0 < x) (h : x ≤ r) (hr : r ≤ 1) (n : ℕ) :
    clip n x r 0 = x ∧ clip n x r (n+1) = r := by
  constructor
  · simp only [clip,Nat.cast_zero,zero_div,max_eq_left hx.le,min_eq_right h]
  · have hh : (n:ℝ)+1 ≠ 0 := by positivity
    rw [clip,Nat.cast_add,Nat.cast_one,div_self hh,max_eq_right (h.trans hr),min_eq_left hr]

theorem clip_inside (h : x ≤ r) (n i : ℕ) : x ≤ clip n x r i ∧ clip n x r i ≤ r :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

theorem step_size (n i : ℕ) (x r : ℝ) :
    0 ≤ clip n x r (i+1) - clip n x r i ∧
    ((n:ℝ)+1)*(clip n x r (i+1) - clip n x r i) ≤ 1 := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have h : (i:ℝ) / ((n:ℝ)+1) ≤ (↑(i+1:ℕ):ℝ)/((n:ℝ)+1) := by
    gcongr
    omega
  constructor
  · exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl h))
  rw [mul_comm,← le_div_iff₀ hp,sub_le_iff_le_add]
  unfold clip
  have hi : (↑(i+1:ℕ):ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1)+(i:ℝ)/((n:ℝ)+1) := by
    push_cast
    ring
  have he : 0 ≤ 1/((n:ℝ)+1) := by positivity
  rw [hi,add_min,add_max]
  exact min_le_min (le_add_of_nonneg_left he) (max_le_max (le_add_of_nonneg_left he) le_rfl)

theorem clip_point (hx : x < clip n x r (i+1)) (hr : clip n x r (i+1) < r) :
    clip n x r (i+1) = point n i := by
  simp only [clip,Nat.cast_add,Nat.cast_one] at *
  have h1 := (min_lt_iff.mp hr).resolve_left (lt_irrefl _)
  rw [min_eq_right h1.le] at hx ⊢
  rw [max_eq_right ((lt_max_iff.mp hx).resolve_left (lt_irrefl _)).le]
  rfl

theorem grid_ready (hn : 0 < n) :
    ∀ᶠ k in atTop, ∀ i ∈ range (n+1), Ready n k (point n i) := by
  rw [Finset.eventually_all]
  intro i _
  exact ready hn (by unfold point; positivity)

def high (n k : ℕ) (x r d : ℝ) (i : ℕ) : Prop :=
  x < point n i ∧ point n i < r ∧ d < excess n k (point n i)

open scoped Classical in
def tally (n k : ℕ) (x r d : ℝ) := ((range (n+1)).filter (high n k x r d)).card

end
end Theory.KitaevCut.Cascade
