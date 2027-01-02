import BulkEdgeSupport

/-! An odd Majorana product with two beta indices can meet only three of its translates. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Theory.KitaevBlock.BulkEdge
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Bulk Surface Closure Interference _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
def site (j : Fin (n+1)) (hi : i ≤ d) : Fin (n+d+1) := ⟨j.val+i, by omega⟩

theorem shift_major (j : Fin (n+1)) (U : BitMat) (hi : i ≤ d) :
    move σz (majorana j U) d i = majorana (site j hi) U := by
  induction d generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ d ih =>
    cases i with
    | zero =>
      rw [move,ih (Nat.zero_le d),← major_cast]
      rfl
    | succ i =>
      rw [move,ih (Nat.le_of_succ_le_succ hi),← major_succ]
      rfl

theorem single_site (j : Fin (n+1)) : Sparse (b j) 1 := by
  refine ⟨b_herm j,b_sq j,fun d i hi => ⟨{i},by simp,fun k hk h => ?_⟩⟩
  rw [b,shift_major j σx hi,shift_major j σx hk]
  apply bracket_zero
  apply b_anti
  intro e
  have w := congrArg Fin.val e
  simp only [site] at w
  exact h (Finset.mem_singleton.mpr (by omega))

def three (r : ℂ) (x y z : Fin m) := r • (c x * b y * b z)

theorem distribute_three (A B C : Register (n+1)) (d i : ℕ) :
    move σz (A*B*C) d i = move σz A d i * move σz B d i * move σz C d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    cases i with
    | zero => simp only [move,back_mul,ih,one_mul]
    | succ i => simp only [move,front_mul,ih,sz_sq,one_mul]

theorem distribute_scale (r : ℂ) (A : Register (n+1)) (d i : ℕ) :
    move σz (r • A) d i = r • move σz A d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move,back_smul,front_smul,ih]

theorem shift_three (r : ℂ) (x y z : Fin (n+1)) (hi : i ≤ d) :
    move σz (three r x y z) d i = three r (site x hi) (site y hi) (site z hi) := by
  rw [three,distribute_scale,distribute_three,c,b,b,shift_major x _ hi,
    shift_major y _ hi,shift_major z _ hi]
  rfl

theorem anti_triples {x y z X Y Z : Fin m} (r : ℂ)
    (hx : x ≠ X) (hyy : y ≠ Y) (hyz : y ≠ Z) (hzy : z ≠ Y) (hzz : z ≠ Z) :
    bracket (three r x y z) (three r X Y Z) = 0 := by
  let V := c x * b y * b z
  have u : V*(c X*b Y*b Z) + (c X*b Y*b Z)*V = 0 := by
    rw [add_comm (V*_)]
    apply anti_three
    · exact eq_neg_of_add_eq_zero_left
        (anti_three (c_anti hx.symm) (cb_anti X y) (cb_anti X z))
    · exact eq_neg_of_add_eq_zero_left
        (anti_three (bc_anti Y x) (b_anti hyy.symm) (b_anti hzy.symm))
    · exact eq_neg_of_add_eq_zero_left
        (anti_three (bc_anti Z x) (b_anti hyz.symm) (b_anti hzz.symm))
  simpa only [bracket,three,V,smul_mul_assoc,mul_smul_comm,← smul_add,smul_zero]
    using congrArg (fun M : Register m => r • r • M) u

theorem sparse_triple (r : ℂ) (x y z : Fin (n+1))
    (h : (three r x y z)ᴴ = three r x y z) (hs : three r x y z * three r x y z = 1) :
    Sparse (three r x y z) 3 := by
  refine ⟨h,hs,fun d i hi => ?_⟩
  refine ⟨{i,y.val+i-z.val,z.val+i-y.val},?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  intro j hj hj'
  rw [shift_three r x y z hi,shift_three r x y z hj]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj'
  apply anti_triples
  all_goals
    intro e
    have w := congrArg Fin.val e
    simp only [site] at w
    omega

end
end Theory.KitaevBlock.BulkEdge
