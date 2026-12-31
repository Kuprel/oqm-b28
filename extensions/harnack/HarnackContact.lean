import HarnackMix

/-!
# A maximum principle for an involution

If the same positive vector is a supersolution for a matrix and its
conjugate by a flip, it controls the flip of the original ground vector.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def Order (A B : Mat n) : Prop := ∀ i j, A i j ≤ B i j

theorem Order.trans (h : Order A B) (k : Order B E) : Order A E :=
  fun i j => (h i j).trans (k i j)

theorem Order.action (h : Order A B) (hu : 0 ≤ u) : A *ᵥ u ≤ B *ᵥ u :=
  fun i => dotProduct_le_dotProduct_of_nonneg_right (h i) hu

theorem Entries.action (h : Entries F) (hu : u ≤ v) : F *ᵥ u ≤ F *ᵥ v :=
  fun i => dotProduct_le_dotProduct_of_nonneg_left hu (h i)

theorem Entries.pos (h : Entries F) (hs : F * F = 1) (hu : ∀ i, 0 < u i) :
    ∀ i, 0 < (F *ᵥ u) i := by
  intro i
  have he : ∃ j, 0 < F i j := by
    by_contra! no
    have w : (F * F) i i = 0 :=
      Finset.sum_eq_zero fun j _ => by change F i j * F j i = 0; rw [le_antisymm (no j) (h i j),zero_mul]
    rw [hs,one_apply_eq] at w
    exact one_ne_zero w
  obtain ⟨j,hj⟩ := he
  exact (mul_pos hj (hu j)).trans_le (Finset.single_le_sum
    (f := fun k => F i k * u k) (fun k _ => mul_nonneg (h i k) (hu k).le) (Finset.mem_univ j))

theorem Above.conjugate (h : Above (F*A*F) v r) (hF : Entries F) (hs : F*F = 1) :
    Above A (F *ᵥ v) r := by
  have e : (F*A*F) *ᵥ v ≤ r • v := h
  have g := hF.action e
  rw [mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,hs,one_mul,mulVec_smul,
    ← mulVec_mulVec] at g
  exact g

theorem minor_contact (ha : Minor A F t) (hx : u ≤ v) {i : Cube n} (he : u i = v i) :
    (A *ᵥ u) i - t * (F *ᵥ u) i ≤ (A *ᵥ v) i - t * (F *ᵥ v) i := by
  simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j;rw [he]
  · linarith only [mul_le_mul_of_nonneg_right (ha i j h) (sub_nonneg.mpr (hx j))]

theorem contact_bound (ht : 0 < t) (hr : 0 ≤ r) (hc : 0 < c) (ha : 0 < a)
    (he : t*c^2*a ≤ (r*c+t)*a) : c ≤ 1+r/t := by
  have h := le_of_mul_le_mul_right he ha
  by_contra! high
  have e : t*c > t+r := by
    have := mul_lt_mul_of_pos_right high ht
    rw [add_mul,one_mul,div_mul_cancel₀ _ ht.ne'] at this
    linarith only [this]
  have l : 1 < c := lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg hr ht.le)) high
  linarith only [h,mul_lt_mul_of_pos_right e hc,mul_lt_mul_of_pos_left l ht]

theorem control (ht : 0 < t) (hr : 0 ≤ r) (hF : Entries F) (hs : F*F = 1)
    (ha : Minor A F t) (hu : ∀ i, 0 < u i) (hg : A *ᵥ u = 0)
    (hv : u ≤ v) (hp : Above A (F *ᵥ v) r) :
    F *ᵥ u ≤ (1+r/t) • v := by
  have l := hF.pos hs (fun i => (hu i).trans_le (hv i))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => u j / (F *ᵥ v) j) Finset.univ_nonempty
  let c := u i / (F *ᵥ v) i
  have hc : 0 < c := div_pos (hu i) (l i)
  have h : u ≤ c • (F *ᵥ v) := fun j => (div_le_iff₀ (l j)).mp (hi j (Finset.mem_univ j))
  have e : u i = c * (F *ᵥ v) i := (div_mul_cancel₀ _ (l i).ne').symm
  have z := minor_contact ha h (i := i) e
  rw [hg,Pi.zero_apply,mulVec_smul,mulVec_smul,mulVec_mulVec v F F,hs,one_mulVec,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at z
  have k : c ≤ 1+r/t := by
    refine contact_bound ht hr hc (l i) ?_
    linarith only [z,mul_le_mul_of_nonneg_left (hF.action hv i) ht.le,
      mul_le_mul_of_nonneg_left (hp i) hc.le,
      mul_le_mul_of_nonneg_left (e.symm.le.trans (hv i)) (mul_pos ht hc).le]
  have y := hF.action h
  rw [mulVec_smul,mulVec_mulVec,hs,one_mulVec] at y
  exact y.trans (smul_le_smul_of_nonneg_right k (fun j => (hu j).le.trans (hv j)))

end
end Theory.KitaevCut.Harnack
