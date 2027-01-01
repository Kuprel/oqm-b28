import WordLengthPair

/-! Products with independently varying nonnegative mixtures on the two sides. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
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

def Blends (A B : Mat n) := ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
  A = a • idle n + b • move n ∧ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ B = c • idle n + d • move n

theorem options {A B : Mat n} (h : Blends A B) (q : Bool) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ op A B q = a • idle n + b • move n := by
  obtain ⟨a,b,ha,hb,e,k⟩ := h
  cases q
  · exact ⟨a,b,ha,hb,e⟩
  · exact k

theorem output_add (l : List Bool) (u v : V n) (a b : ℝ) :
    output l (a • u+b • v) = a • output l u + b • output l v := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l q ih =>
    rw [output_last,output_last,output_last,ih,mulVec_add,mulVec_smul,mulVec_smul]

theorem recover {A B : Mat n} (h : Blends A B) (l : List Bool) (u v : V n)
    (neg : applyWord A B u l ⬝ᵥ v < 0) :
    ∃ r : List Bool, r.length = l.length ∧ output r u ⬝ᵥ v < 0 := by
  induction l generalizing u with
  | nil => exact ⟨[],rfl,neg⟩
  | cons q l ih =>
    obtain ⟨r,hr,e⟩ := ih _ neg
    obtain ⟨a,b,ha,hb,k⟩ := options h q
    rw [k,add_mulVec,smul_mulVec,smul_mulVec,output_add,add_dotProduct,
      smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at e
    by_cases s : output r (idle n *ᵥ u) ⬝ᵥ v < 0
    · exact ⟨false::r,by simp [hr],s⟩
    · have g : output r (move n *ᵥ u) ⬝ᵥ v < 0 := lt_of_not_ge fun t =>
        e.not_ge (add_nonneg (mul_nonneg ha (not_lt.mp s)) (mul_nonneg hb t))
      exact ⟨true::r,by simp [hr],g⟩

theorem mixed {A B C E : Mat n} (ha : Blends A B) (hb : Blends C E)
    (hn : 0 < n) (hi : i ≤ n) {l r : List Bool}
    (h : 4*(l.length+r.length) ≤ n) :
    0 ≤ applyWord A B (seed n false) l ⬝ᵥ skip n i *ᵥ applyWord C E (seed n true) r := by
  by_contra! neg
  obtain ⟨a,ea,g⟩ := recover ha l _ _ neg
  rw [symm_dot (skip_symm _ _),dotProduct_comm] at g
  obtain ⟨b,eb,p⟩ := recover hb r _ _ g
  rw [dotProduct_comm,← symm_dot (skip_symm _ _)] at p
  exact p.not_ge (length hn hi (l := a) (r := b) (by omega))

theorem regular (n : ℕ) : Blends (PowerWords.low n) (PowerWords.high n) :=
  ⟨250,49,by norm_num,by norm_num,rfl,25,9,by norm_num,by norm_num,rfl⟩

theorem no_short (hn : 0 < n) (hi : i ≤ n) (j k : ℕ) (h : 4*(j+k) ≤ n) :
    ¬ badPair (idle n) (move n) (seed n false) (seed n true) i j k ∧
    ¬ badPair (PowerWords.low n) (PowerWords.high n) (seed n false) (seed n true) i j k := by
  constructor
  · rintro ⟨l,r,hl,hr,neg⟩
    exact neg.not_ge (length hn hi (by omega))
  · rintro ⟨l,r,hl,hr,neg⟩
    exact neg.not_ge (mixed (regular n) (regular n) hn hi (by omega))

end
end Theory.KitaevCut.WordLength
