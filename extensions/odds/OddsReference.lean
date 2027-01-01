import OddsUniform

/-!
# An explicit rational change of variable preserving every finite crossing
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def first (n : ℕ) : ℝ := 4*(n:ℝ)+2
def second (n : ℕ) : ℝ := 4*(n:ℝ)-2
def last (n : ℕ) : ℝ := (n:ℝ)+1
def total (n : ℕ) (r : ℝ) := first n + second n*r + last n*r^2
def point (n : ℕ) (r : ℝ) := (second n*r+2*last n*r^2)/total n r

theorem second_pos (hn : 0 < n) : 0 < second n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold second; linarith

theorem total_pos (hn : 0 < n) (hr : 0 < r) : 0 < total n r := by
  have hs := second_pos hn
  unfold total first last
  positivity

theorem point_pos (hn : 0 < n) (hr : 0 < r) : 0 < point n r := by
  have hs := second_pos hn
  refine div_pos ?_ (total_pos hn hr)
  unfold last
  positivity

theorem within (hn : 0 < n) (hr : 0 < r) (hu : r < 1) : point n r ∈ Ioo (0:ℝ) 1 := by
  refine ⟨point_pos hn hr,?_⟩
  rw [point,div_lt_iff₀ (total_pos hn hr),total,one_mul]
  have h1 : last n*r^2 < last n := mul_lt_of_lt_one_right
    (by unfold last; positivity) (by nlinarith)
  have h2 : last n < first n := by
    unfold last first
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  linarith only [h1,h2]

theorem rising (hn : 0 < n) (ha : 0 < a) (hab : a < b) : point n a < point n b := by
  have hb := ha.trans hab
  rw [point,point,div_lt_div_iff₀ (total_pos hn ha) (total_pos hn hb)]
  have h1 : 0 < first n := by unfold first; positivity
  have h2 := second_pos hn
  have h3 : 0 < last n := by unfold last; positivity
  have hh : 0 < (b-a)*(first n*second n + 2*first n*last n*(a+b) + second n*last n*a*b) := by
    have : 0 < b-a := sub_pos.mpr hab
    positivity
  unfold total
  linarith only [hh]

theorem fixed_zero (ht : 0 < t) (hz : signed n t = 0) :
    density n t = point n t := by
  rw [density_eq,linear ht (mode_good ht n),growth_eq,hz,point,total,second,first,last]
  congr 1 <;> ring

end
end Theory.KitaevCut.Odds
