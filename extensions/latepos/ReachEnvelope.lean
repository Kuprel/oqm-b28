import ReachBrackets

/-!
# A nonnegative local bound weighted by set bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x : Vec n}

def four (i : ℕ) (x : Vec n) :=
  bit i x + bit i (pair (i+1) x) + bit (i+1) x + bit (i+2) x

theorem four_succ (i : ℕ) (x : Vec (n+1)) :
    kept (four (i+1) x) = four i (kept x) ∧ added (four (i+1) x) = four i (added x) := by
  simp only [four,sum_kept,sum_added,(bit_succ ..).1,(bit_succ ..).2,
    (pair_succ ..).1,(pair_succ ..).2,and_self]

theorem four_first (x : Vec (n+1)) :
    added (four 0 x) = kept x + J n *ᵥ kept x + T n *ᵥ added x + bit 1 (added x) := by
  simp only [four,sum_added,bit0,(halves_T _).2,(bit_succ ..).2,(pair_succ ..).1,pair0]

def localSum (x : Vec n) := ∑ i ∈ range n, selectAt i (four i x)

theorem local_step (x : Vec (n+1)) :
    kept (localSum x) = localSum (kept x) ∧
    added (localSum x) = added (four 0 x) + localSum (added x) := by
  rw [localSum,sum_range_succ',sum_kept,sum_added,(select_zero _).1,(select_zero _).2,
    add_zero,add_comm _ (added (four 0 x))]
  constructor
  · funext a
    let b : Cube (n+1) := Sum.inl a
    change (∑ i ∈ range n, selectAt (i+1) (four (i+1) x)) b = _
    rw [Finset.sum_apply,localSum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun ((select_succ i (four (i+1) x)).1.trans (congrArg (selectAt i) (four_succ i x).1)) a
  · congr 1
    funext a
    let b : Cube (n+1) := Sum.inr a
    change (∑ i ∈ range n, selectAt (i+1) (four (i+1) x)) b = _
    rw [Finset.sum_apply,localSum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun ((select_succ i (four (i+1) x)).2.trans (congrArg (selectAt i) (four_succ i x).2)) a

theorem two_terms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(-2:ℝ)*a + 2*b| ≤ 2*(a+b) := by
  rw [abs_le]
  constructor <;> linarith

theorem sides_bound {x y : Vec (n+1)}
    (hk : ∀ a, |kept x a| ≤ kept y a) (ha : ∀ a, |added x a| ≤ added y a) :
    ∀ a, |x a| ≤ y a := by
  rintro (a|a)
  · exact hk a
  · exact ha a

theorem pair_envelope (hx : 0 ≤ x) (a : Cube n) :
    |(drift (J n) *ᵥ x) a| ≤ 2*((T n *ᵥ x) a + bit 1 x a) := by
  cases n with
  | zero =>
    rw [drift,J,T,mul_one,one_mul,sub_self,zero_mulVec,one_mulVec,Pi.zero_apply,abs_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (hx a) (hx a))
  | succ n =>
    rw [drift_pair]
    have h := block_pair ((-2:ℝ) • T n) ((2:ℝ) • 1)
      ((-2:ℝ) • 1) ((2:ℝ) • T n) x
    simp only [smul_mulVec,one_mulVec] at h
    suffices hs : ∀ b, |((fromBlocks ((-2:ℝ) • T n) ((2:ℝ) • 1)
        ((-2:ℝ) • 1) ((2:ℝ) • T n)) *ᵥ x : Vec (n+1)) b| ≤
        ((2:ℝ) • (T (n+1) *ᵥ x + bit 1 x)) b from hs a
    apply sides_bound
    · rw [h.1,sc_top,sum_kept,(halves_T _).1,(bit_succ ..).1,bit0,
        add_comm (added x)]
      exact fun b => two_terms (T_pos (keep_pos hx) b) (add_pos hx b)
    · rw [h.2,sc_bot,sum_added,(halves_T _).2,(bit_succ ..).2,bit0]
      exact fun b => two_terms (keep_pos hx b) (T_pos (add_pos hx) b)

end
end Theory.KitaevCut.Reach
