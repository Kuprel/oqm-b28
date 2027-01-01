import PackedCutSound

/-!
# A checked certificate gives a monotone ratio and a unique root
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def StrictTable (n : ℕ) : Prop :=
  ∃ (V : ℕ → Column n) (A : ℕ → ℝ),
    Witness (2^n) (delta n) V A ∧ Ordered (2^n) A (total V) ∧
    ∀ j < 2^n, A j * total V (j+1) < A (j+1) * total V j

theorem checked_table {w : Cube n → ℕ} {p q : ℕ}
    (h : checked n (2^n) s r p q w = true) : StrictTable n := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,hs⟩,hbs⟩,hbs'⟩,hp⟩,hq⟩,hw⟩,he⟩,hz⟩,hq0⟩,hp1⟩,hr⟩
  have hb : 2*2^r < 2^s := (Nat.mul_le_mul_right _ (show 2 ≤ 7*n+5 by omega)).trans_lt hbs
  have wh := checked_witness (w := w) hs hb hp (every_true hw) hbs
    (by intro x; exact eq_of_beq (every_true he x))
  let V := realCol (rows s r (2^n) w)
  let A (i : ℕ) : ℝ := digit s r p i
  have e (i : ℕ) (hi : i ≤ 2^n) : total V i = (digit s r q i : ℝ) :=
    checked_sum hs hb hq (every_true hw) hbs' hz i hi
  have g (j : ℕ) (hj : j < 2^n) : 0 < digit s r q j ∧
      digit s r p j * digit s r q (j+1) < digit s r p (j+1) * digit s r q j := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using steps_true hr j hj
  have z (j : ℕ) (hj : j < 2^n) : A j * total V (j+1) < A (j+1) * total V j := by
    rw [e (j+1) hj,e j hj.le]
    unfold A
    exact_mod_cast (g j hj).2
  refine ⟨V,A,wh,⟨hm,?_,?_,?_,fun j hj => (z j hj).le⟩,z⟩
  · intro j hj
    rw [e j hj.le]
    exact_mod_cast (g j hj).1
  · rw [e _ le_rfl,hq0,Int.cast_zero]
  · unfold A
    exact_mod_cast hp1

theorem StrictTable.oneColumn (h : StrictTable n) : OneColumn n := by
  obtain ⟨V,A,wh,ho,_⟩ := h
  exact ⟨_,_,_,_,_,wh,ho⟩

theorem StrictTable.unique (h : StrictTable n) :
    ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := SourcePoly.unique (.inl h.oneColumn)

theorem StrictTable.ratio (h : StrictTable n) :
    ∃ A B : ℕ → ℝ, StrictMonoOn (fun t => poly (2^n) A t / poly (2^n) B t) (Ioi 0) ∧
      ∀ t : ℝ, 0 < t → 0 < poly (2^n) B t ∧ ((D t n).det = 0 ↔ poly (2^n) A t = 0) := by
  obtain ⟨V,A,wh,ho,_⟩ := h
  exact ⟨A,total V,ho.strict,fun _ ht => ⟨ho.positive ht,wh.zero_iff ht (ho.positive ht).ne'⟩⟩

end
end Theory.KitaevCut.PackedCut
