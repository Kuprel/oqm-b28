import GreenLimitSource

/-!
# Constant row sums in the odd sector
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

theorem half_part (i : Fin (n+3)) (v : Green.Vec n) (x : Green.Index n) :
    part (1/2) i v x = if x i = 0 then (v x - v (pairFlip (i+1) x))/2 else 0 := by
  unfold part z
  split <;> ring

theorem maximal_moves (hv : Green.op (1/2) n *ᵥ v = 0)
    {x : Green.Index n} (hx : negative x)
    (hm : ∀ y, negative y → v y ≤ v x) (i : Fin (n+3)) (hi : x i = 0) :
    v (pairFlip (i+1) x) = v x := by
  have he := congrFun hv x
  rw [op_eq _ _ hx,Pi.zero_apply] at he
  have hl (j : Fin (n+3)) (_ : j ∈ Finset.univ) : 0 ≤ part (1/2) j v x := by
    rw [half_part]
    split
    · exact div_nonneg (sub_nonneg.mpr (hm _ (by rw [negative,parity_pair];exact hx)))
        (by norm_num)
    exact le_rfl
  have hs := (Finset.sum_eq_zero_iff_of_nonneg hl).mp
    ((mul_eq_zero.mp he).resolve_left (by norm_num)) i (Finset.mem_univ _)
  rw [half_part,ite_eq_left hi] at hs
  linarith only [hs]

theorem half_constant (hv : Green.op (1/2) n *ᵥ v = 0) :
    ∀ y, negative y → v y = v (ref n) := by
  let M := Finset.univ.filter (@negative (n+3))
  have hr : ref n ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ref_neg n⟩
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image M v ⟨_,hr⟩
  have hx' := (Finset.mem_filter.mp hx).2
  let T := fun z => negative z ∧ v z = v x
  have step (i : Fin (n+3)) (z : Green.Index n) (hz : T z) (he : z i = 0) :
      T (pairFlip (i+1) z) := by
    have h (w) (hw : negative w) : v w ≤ v z :=
      (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)).trans_eq hz.2.symm
    exact ⟨by rw [negative,parity_pair];exact hz.1,
      (maximal_moves hv hz.1 h _ he).trans hz.2⟩
  have same {z} (hz : negative z) : T z :=
    connected (by omega) step (fun _ ht => ht.1) (x := x) ⟨hx',rfl⟩ hz
  exact fun _ hy => (same hy).2.trans (same (ref_neg n)).2.symm

theorem positive_constant (hp : Green.Source P)
    (hg : Green.Resolvent (9/20) P G) (hh : Green.Resolvent (5/11) P H) :
    ∃ c : ℝ, 0 < c ∧ keep (P *ᵥ uniform n) = c • uniform n := by
  have he := half_constant (source_kernel hp hg hh)
  refine ⟨keep (P *ᵥ uniform n) (ref n),?_,?_⟩
  · rw [keep_apply _ (ref_neg n),mulVec,dotProduct]
    refine Finset.sum_pos' ?_ ⟨ref n,Finset.mem_univ _,?_⟩
    · intro i _
      apply mul_nonneg (hp.positive _ _)
      unfold uniform keep
      split <;> norm_num
    rw [uniform_apply (ref_neg n),mul_one]
    exact hp.atRef
  funext y
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hy : negative y
  · rw [uniform_apply hy,mul_one]
    exact he y hy
  rw [keep_ok _ y hy,uniform_ok n y hy,mul_zero]

end
end Theory.KitaevPauli.Ring.GreenLimit
