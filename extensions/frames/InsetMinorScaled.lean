import InsetMinorChecks

/-!
# Real matrices represented by the integer arrays
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Guard Matrix Finset
noncomputable section

def scaled (x : ℤ) (b : ℕ) := (x:ℝ)/2^b

namespace ListData
variable (v : ListData)

def source : Matrix X X ℝ := .of fun i j => scaled (rev 496 (v.e i) j) 98
def target : Matrix Y Y ℝ := .of fun i j => scaled (elem (v.f i) j) 98
def delta : Matrix Y X ℝ := .of fun i j => scaled (elem (v.k i) j) 120
def first : Matrix Y X ℝ := .of fun i j => scaled (elem (v.t j) i) 110
def second : Matrix Y X ℝ := .of fun i j => scaled (rev 492 (v.w j) i) 110
def factor : Matrix X X ℝ := .of fun i j => scaled (elem (v.c j) i) 110

end ListData

variable {v : ListData}

theorem scaled_bound {x : ℤ} {d : ℕ} (h : x.natAbs ≤ d) (b : ℕ) :
    |scaled x b| ≤ (d:ℝ) / 2^b := by
  rw [scaled,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^b)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show |x| ≤ (d:ℤ) by rw [abs_le]; omega)

theorem packed_eval {d x y : ℕ} (hp : 0 < d) (hd : d ≤ 2048)
    (hx : ∀ j : Fin d, digit x j < 2*bias)
    (hy : ∀ j : Fin d, digit y j < 2*bias)
    (a b : ℕ) :
    ∑ j : Fin d, scaled (elem x j) a * scaled (rev d y j) b =
      scaled (dot d x y) (a+b) := by
  rw [packed hp hd hx hy]
  simp only [scaled,Int.cast_sum,Int.cast_mul,div_mul_div_comm,← pow_add,Finset.sum_div]

theorem Accepted.symE (h : Accepted v) : v.sourceᵀ = v.source := by
  ext i j
  exact congrArg (scaled · 98) (h.E j i).1.1.2

theorem Accepted.symF (h : Accepted v) : v.targetᵀ = v.target := by
  ext i j
  exact congrArg (scaled · 98) (h.F j i).2

theorem Accepted.maxE (h : Accepted v) (i j : X) : |v.source i j| ≤ 2^30 :=
  (scaled_bound (h.E i j).1.1.1.2 98).trans (by norm_num)

theorem Accepted.maxF (h : Accepted v) (i j : Y) : |v.target i j| ≤ 2^30 :=
  (scaled_bound (h.F i j).1.2 98).trans (by norm_num)

theorem Accepted.maxT (h : Accepted v) (i : Y) (j : X) : |v.first i j| ≤ 4 :=
  (scaled_bound (h.T j i).1.1.1.2 110).trans (by norm_num)

theorem Accepted.maxW (h : Accepted v) (i : Y) (j : X) : |v.second i j| ≤ 1024 :=
  (scaled_bound (h.T j i).2 110).trans (by norm_num)

theorem Accepted.calcE (h : Accepted v) (i : Y) (j : X) :
    (v.delta * v.source) i j = scaled (dot 496 (v.k i) (v.e j)) 218 := by
  rw [← h.symE]
  exact packed_eval (by decide) (by decide)
    (fun k => (h.KE i k).1.1) (fun k => (h.E j k).1.1.1.1) 120 98

theorem Accepted.calcF (h : Accepted v) (i : Y) (j : X) :
    (v.target * v.first) i j = scaled (dot 492 (v.f i) (v.rt j)) 208 := by
  have ht (k : Y) := (h.T j k).1.1.2
  rw [Matrix.mul_apply]
  simp only [ListData.first, of_apply, ht]
  exact packed_eval (by decide) (by decide) (fun k => (h.F i k).1.1)
    (fun k => reverse_safe (fun r => (h.T j r).1.1.1.1) ht k k.isLt) 98 110

theorem Accepted.calcTW (h : Accepted v) (i j : X) :
    (v.firstᵀ * v.second) i j = scaled (dot 492 (v.t i) (v.w j)) 220 := by
  exact packed_eval (by decide) (by decide)
    (fun k => (h.T i k).1.1.1.1) (fun k => (h.T j k).1.2) 110 110

theorem Accepted.calcC (h : Accepted v) (i j : X) :
    (v.factorᵀ * v.factor) i j = scaled (dot 496 (v.c i) (v.rc j)) 220 := by
  have hc (k : X) := (h.E j k).2
  rw [Matrix.mul_apply]
  simp only [transpose_apply,ListData.factor,of_apply,hc]
  exact packed_eval (by decide) (by decide) (fun k => (h.E i k).1.2)
    (fun k => reverse_safe (fun r => (h.E j r).1.2) hc k k.isLt) 110 110

end
end Theory.KitaevCut.Inset.Machine.Minor
