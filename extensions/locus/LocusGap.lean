import LocusBridge

/-!
# A second transition leaves an interval of nonnegative coefficients in every late row
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem eventually_thin
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    {d : ℕ} (hd : 0 < d) :
    ∃ k : ℕ, ∀ n ≥ k, Thin n d := by
  let e := 1/(2*(d:ℝ))
  have he : 0 < e := by unfold e; positivity
  have he' : 1/(d:ℝ) = 2*e := by unfold e; field_simp
  obtain ⟨k,hk⟩ := convergence he
  refine ⟨k+1,fun n hn i j hij => ?_⟩
  have hn₀ : 0 < n := by omega
  rw [narrow_iff hn₀ hd hij,he']
  by_contra! hg
  obtain ⟨hl,hr⟩ := hk n (by omega)
  obtain ⟨y,hy,hy'⟩ := hr _ ⟨j,hij.2.1,rfl⟩
  let m := (node (size n) i + node (size n) j)/2
  have hx : m ∈ Icc 0 (coordinate p) := by
    unfold m
    refine ⟨by unfold node; positivity,?_⟩
    linarith only [hg,(last_zero hp).2 hy,(abs_lt.mp hy').2]
  obtain ⟨z,hz,hz'⟩ := hl m ((full_iff hp).mp h hx)
  rw [abs_lt] at hz'
  unfold m at hz'
  exact missing hn₀ hij hz (by linarith only [hg,hz'.2]) (by linarith only [hg,hz'.1])

theorem hole
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < coordinate p ∧
      (∀ x ∈ Icc a b, x ∉ zeroSet) ∧ ∃ k : ℕ, ∀ n ≥ k, ∃ i j : ℕ,
        Consecutive n i j ∧ node (size n) i < a ∧ b < node (size n) j := by
  obtain ⟨x,hx,hno⟩ := Set.not_subset.mp (mt (full_iff hp).mpr h)
  have h₁ := lt_of_le_of_ne hx.1 (fun he => hno (he ▸ zero_mem))
  have h₂ := lt_of_le_of_ne hx.2 (fun he => hno (he.symm ▸ (last_zero hp).1))
  obtain ⟨e,he,hu⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x hno
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt h₁ (show x-e < x by linarith))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min h₂ (show x < x+e by linarith))
  have ha₀ := (max_lt_iff.mp ha).1
  have hab := ha'.trans hb
  have hbp := (lt_min_iff.mp hb').1
  have ho : ∀ y ∈ Icc a b, y ∉ zeroSet := by
    intro y hy
    apply hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hy.1,hy.2,(max_lt_iff.mp ha).2,(lt_min_iff.mp hb').2]
  have h₃ := (coordinate_mem hp.1.1).2
  obtain ⟨k,hk⟩ := exclude isCompact_Icc (Icc_subset_Icc ha₀.le (hbp.le.trans h₃)) ho
  obtain ⟨l,hl⟩ := eventually_atTop.1 ((right_limit hp).eventually (lt_mem_nhds hbp))
  exact ⟨a,b,ha₀,hab,hbp,ho,max k l + 1,fun n hn => cross (by omega : 0 < n)
    ha₀ hab.le (hl n (by omega)) (hk n (by omega))⟩

end
end Theory.KitaevCut.Locus
