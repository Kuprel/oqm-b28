import WordFractionCross

/-! A geometric bound for independently chosen words from the two starting vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordFraction
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

open WordLength
variable {M : Action n} {v₁ v₂ v₃ v₄ : V n}

def Enough (n j k : ℕ) : Prop := 1 ≤ rate n ^ j + rate n ^ k

theorem compare_words (hn : 3 ≤ n) (hi : i ≤ n) (j : ℕ) (l r : List Bool) :
    (rate n ^ l.length + rate n ^ r.length - 1) * (leftWord n l ⬝ᵥ rightWord n r) ≤
      leftWord n l ⬝ᵥ mark n i (WordLength.X j (rightWord n r)) := by
  obtain ⟨x,hx⟩ := full_word hn (marked hi) (initial n false) (left_seed n i) l
  obtain ⟨y,hy⟩ := full_word hn (pushed n j) (initial n true) (right_seed n j) r
  have f := separate hx hy (built l (initial n false)) (built r (initial n true))
  rw [mark_dot,push_at] at f
  exact f

theorem base_pair (hn : 3 ≤ n) (hi : i ≤ n) {l r : List Bool}
    (h : Enough n l.length r.length) :
    0 ≤ leftWord n l ⬝ᵥ skip n i *ᵥ rightWord n r := by
  rw [flip_bond]
  exact (mul_nonneg (sub_nonneg.mpr h) (against _ _ _)).trans (compare_words hn hi _ l r)

theorem blend_pair {A B C E : Mat n} (ha : Blends A B) (hb : Blends C E)
    (hn : 3 ≤ n) (hi : i ≤ n) {l r : List Bool}
    (h : Enough n l.length r.length) :
    0 ≤ applyWord A B (seed n false) l ⬝ᵥ skip n i *ᵥ applyWord C E (seed n true) r := by
  by_contra! neg
  obtain ⟨a,ea,g⟩ := recover ha l _ _ neg
  rw [symm_dot (skip_symm _ _),dotProduct_comm] at g
  obtain ⟨b,eb,p⟩ := recover hb r _ _ g
  rw [dotProduct_comm,← symm_dot (skip_symm _ _)] at p
  exact p.not_ge (base_pair hn hi (l := a) (r := b) (by rw [ea,eb];exact h))

theorem passes (hn : 3 ≤ n) (hi : i ≤ n) (j k : ℕ) (h : Enough n j k) :
    ¬ badPair (idle n) (move n) (seed n false) (seed n true) i j k ∧
    ¬ badPair (PowerWords.low n) (PowerWords.high n) (seed n false) (seed n true) i j k := by
  constructor
  · rintro ⟨l,r,hl,hr,neg⟩
    exact neg.not_ge (base_pair hn hi (l := l) (r := r) (by rw [hl,hr];exact h))
  · rintro ⟨l,r,hl,hr,neg⟩
    exact neg.not_ge (blend_pair (regular n) (regular n) hn hi (by rw [hl,hr];exact h))

end
end Theory.KitaevCut.WordFraction
