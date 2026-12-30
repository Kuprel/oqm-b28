import InsetIronStorage
import InsetIronApprox

/-!
# The two child blocks in a storage test

The child ports select disjoint consecutive coordinates. Embedding
the storage matrix at either position shifts each packed row.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Finset Matrix Ends

variable {m n k : ℕ} {A : Board}

theorem diag_fit (n : ℕ) (c : ℤ) : Board.Fits n n (diag c) := by
  refine ⟨fun i hi => ?_,fun i _ j _ => ?_⟩
  · simp [diag,pack,ite_mul,hi]
  · simp only [diag,Int.natCast_natAbs]
    split <;> simp

theorem pack_block (f : ℕ → ℤ) (hk : k+n ≤ m) :
    pack m (fun j => if k ≤ j ∧ j < k+n then f (j-k) else 0) =
    pack n f * (radix:ℤ)^k := by
  rw [pack,pack,← Nat.add_sub_of_le hk,sum_range_add,sum_range_add]
  have h1 : ∑ j ∈ range k, (if k ≤ j ∧ j < k+n then f (j-k) else 0) * (radix:ℤ)^j = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [ite_eq_right (by have := mem_range.mp hi; omega)]
    simp
  rw [h1,zero_add]
  have h2 : ∑ i ∈ range (m-(k+n)),
      (if k ≤ (k+n)+i ∧ (k+n)+i < k+n then f ((k+n)+i-k) else 0) *
        (radix:ℤ)^((k+n)+i) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [ite_eq_right (by omega)]
    simp
  rw [h2,add_zero,Finset.sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  have := mem_range.mp hi
  rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,Nat.add_comm k i,pow_add,mul_assoc]

theorem block_fit (ha : Board.Fits n n A) (hk : k+n ≤ m) :
    Board.Fits m m (block k n A) := by
  refine ⟨fun i _ => ?_,fun i _ j _ => ?_⟩
  · by_cases h : k ≤ i ∧ i < k+n
    · simp only [block,h.1,h.2,true_and,ite_true]
      rw [ha.packed (i-k) (by omega),pack_block _ hk]
    · have he (j : ℕ) : ¬(k ≤ i ∧ i < k+n ∧ k ≤ j ∧ j < k+n) := by omega
      simp [block,h,he,pack]
  · simp only [block]
    split
    · exact ha.limit _ (by omega) _ (by omega)
    · simp

theorem twice_fit (ha : Board.Fits n n A) : Board.Fits (width n) (width n) (twice n A) :=
  (block_fit ha (by unfold width; omega : 1+n ≤ width n)).plus
    (block_fit ha (by unfold width; omega : 1+n+n ≤ width n))

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem diag_mat (p : Frame I) (u : ℕ) (c : ℤ) :
    (diag c).mat p p u = ((c:ℝ)/u) • (1 : Matrix I I ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [Board.mat,diag,p.inj.eq_iff,h]

theorem twice_mat (p : Frame I) (t : Basis I) (u : ℕ) (A : Board) :
    (twice p.n A).mat p.extra p.extra u =
    pull (t.ports.child false) (A.mat p p u) + pull (t.ports.child true) (A.mat p p u) := by
  have h (i : I) : p.val i < p.n := p.bound i
  have hl (i : I) : 1+p.val i < 1+p.n := by have := h i; omega
  have hr (i : I) : 1+p.n ≤ 1+(p.n+p.val i) := by omega
  have ht (i : I) : 1+(p.n+p.val i) < 1+p.n+p.n := by have := h i; omega
  have hn (i : I) : 1+(p.n+p.val i)-(1+p.n) = p.val i := by omega
  ext (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) <;>
    simp [twice,Board.mat,Board.add,block,Frame.extra,Frame.plus,Frame.bit,Frame.single,Frame.times,
      pull,Basis.ports,Matrix.mul_apply,hl,not_le_of_gt (hl _),hr,not_lt_of_ge (hr _),ht,hn]

end
end Theory.KitaevCut.Inset.Machine.Iron
