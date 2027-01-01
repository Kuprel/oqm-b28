import CutBlocksBox

/-!
# Residual bounds and reconstruction of the intermediate vector
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

def errorTest (k c : ℕ) (p h a : ℤ) (W : Cube c → ℕ) (i : Cube c) : Bool :=
  let T := blockCharge k p den c W i
  let S := spread k (h*a-1)
  ok k (S-T) && ok k (S+T)

theorem Grid.error_ok (hc : Grid k c p h a W V U R)
    (hg : ∀ i, errorTest k c p h a W i = true) :
    ∀ x, |mix p den (join k c W) x| < h*a := by
  simp only [errorTest,Bool.and_eq_true] at hg
  have hw := blocks_bounded (by decide) hc.fst
  have H := hc.product
  have f : ∀ x, 0 ≤ (h*a-1) - mix p den (join k c W) x := by
    refine ok_at ?_ _ ?_ (fun i => (hg i).1)
    · intro x
      have := abs_le.mp (hc.applied (join_tiny hc.fst) x)
      dsimp only;rw [abs_le];omega
    · intro i;rw [ev_sub,ev_spread,eval_block hw]
  have g : ∀ x, 0 ≤ (h*a-1) + mix p den (join k c W) x := by
    refine ok_at ?_ _ ?_ (fun i => (hg i).2)
    · intro x
      have := abs_le.mp (hc.applied (join_tiny hc.fst) x)
      dsimp only;rw [abs_le];omega
    · intro i;rw [ev_add,ev_spread,eval_block hw]
  intro x
  have := f x
  have := g x
  rw [abs_lt];omega

def midTest (k c : ℕ) (p : ℤ) (U R : Cube c → ℕ) (i : Cube c) : Bool :=
  decide (blockCharge k p den c U i = (R i:ℤ) - spread k ((2:ℤ)^236))

theorem Grid.mid_eq (hc : Grid k c p h a W V U R)
    (hg : ∀ i, midTest k c p U R i = true) :
    mix p den (join k c U) = shifted k c 236 R := by
  simp only [midTest,decide_eq_true_eq] at hg
  have hu := blocks_bounded (by decide) hc.trd
  have hr := blocks_bounded (by decide) hc.aux
  funext x
  obtain ⟨i,j,rfl⟩ := link_onto k c x
  have e : (fun j => mix p den (join k c U) (link k c i j)) =
      fun j => shifted k c 236 R (link k c i j) := by
    apply ev_eq (s := width)
    · rw [eval_block hu,eval_shifted hr,hg]
    intro z
    have u := abs_le.mp (hc.applied (join_tiny hc.trd) (link k c i z))
    have v := abs_le.mp (shifted_bound (by decide) hc.aux (link k c i z))
    rw [abs_lt];unfold width;omega
  exact congrFun e j

theorem link_eq_vac (k c : ℕ) (i : Cube c) (j : Cube k) :
    link k c i j = vac (k+c) ↔ i = vac c ∧ j = vac k := by
  induction c with
  | zero => cases i;exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ c ih =>
    cases i with
    | inl i =>
      change (Sum.inl (β := Cube (k+c)) (link k c i j) = Sum.inl (vac (k+c))) ↔
        Sum.inl (β := Cube c) i = Sum.inl (vac c) ∧ j = vac k
      simp only [Sum.inl.injEq,ih]
    | inr i =>
      change (Sum.inr (α := Cube (k+c)) (link k c i j) = Sum.inl (vac (k+c))) ↔
        Sum.inr (α := Cube c) i = Sum.inl (vac c) ∧ j = vac k
      simp

def bonus (c : ℕ) (i : Cube c) : ℤ := if index c i = 0 then 2^342 else 0

theorem ev_bonus (k c : ℕ) (i : Cube c) :
    ev width (fun j => extra (k+c) (link k c i j)) = bonus c i := by
  have e : index c i = 0 ↔ i = vac c := by
    rw [← index_zero c]
    exact (index_injective c).eq_iff
  by_cases h : i = vac c
  · have f : (fun j => extra (k+c) (link k c i j)) = extra k := by
      funext j;simp only [extra,link_eq_vac,h,true_and]
    rw [f,ev_extra,bonus,ite_eq_left (e.mpr h)]
  · simp [bonus,extra,link_eq_vac,h,ev,e]


end
end Theory.KitaevCut.CutBits
