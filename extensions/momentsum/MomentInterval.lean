import MomentCompact

/-!
# An equivalent family of finite polynomial separations

The two lengths and their rational separating value can all vary.
Only the sign of an integer polynomial on a bounded interval is needed
on each side.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

def Left (n : ℕ) (r : ℝ) : Prop :=
  ∀ x ∈ Icc (1/(2*((n:ℝ)+1))) r, evaluate x (test n) < 0

def Right (m : ℕ) (r : ℝ) : Prop :=
  ∀ y ∈ Icc r 1, 0 < evaluate y (test m)

def Separated : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (r : ℚ), n < m ∧ 0 < (r:ℝ) ∧ (r:ℝ) < 1 ∧ Left n r ∧ Right m r

theorem left_no_hit (hr : r ≤ 1) :
    Left n r ↔ ∀ t ∈ hit n, r < t := by
  constructor
  · intro h t ht
    exact not_le.mp fun hle => (h t ⟨hit_away ht.1 ht.2.1 ht.2.2,hle⟩).not_ge ht.2.2
  · intro h t ht
    have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    exact not_le.mp fun he => (h t ⟨ht₀,ht.2.trans hr,he⟩).not_ge ht.2

theorem high_positive (ht : lastLimit < t) : 0 < bulk t := by
  have h := (rootLimit_mem.1.trans rootLimit_le_lastLimit).trans_lt ht
  have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  exact lt_of_le_of_ne (density_nonneg ha)
    fun he => ht.not_ge (le_lastLimit_of_zero h he.symm)

theorem last_lt_one : lastLimit < 1 :=
  (lastLimit_lt 0).trans_le (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2

theorem left_exists
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (n : ℕ) :
    ∃ r : ℚ, lastLimit < (r:ℝ) ∧ (r:ℝ) < 1 ∧ Left n r := by
  by_cases hn : (hit n).Nonempty
  · obtain ⟨x,hx,hmin⟩ := (hit_compact n).exists_isLeast hn
    have ht : lastLimit < x := by
      apply not_le.mp
      intro he
      have hz := (Descent.limit_zero_iff hx.1).mp (Descent.limit_interior hp h hx.1 he)
      exact ((zero_iff hx.1).mp hz n).not_ge hx.2.2
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ht
    have hl := hr'.trans_le hx.2.1
    exact ⟨r,hr,hl,(left_no_hit hl.le).mpr fun _ h' => hr'.trans_le (hmin h')⟩
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn last_lt_one
  exact ⟨r,hr,hr',(left_no_hit hr'.le).mpr fun z hz => False.elim (hn ⟨z,hz⟩)⟩

theorem uniform_right (hr : lastLimit < r) (hr' : r ≤ 1) :
    ∃ N : ℕ, ∀ m ≥ N, Right m r :=
  compact_positive ((rootLimit_mem.1.trans rootLimit_le_lastLimit).trans_lt hr)
    hr' (fun _ h => high_positive (hr.trans_le h.1))

theorem single_iff_separated
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Separated := by
  constructor
  · intro h n
    obtain ⟨r,hr,hr',hl⟩ := left_exists hp h n
    obtain ⟨N,hN⟩ := uniform_right hr hr'.le
    exact ⟨N+n+1,r,by omega,
      (rootLimit_mem.1.trans rootLimit_le_lastLimit).trans_lt hr,hr',hl,
      hN _ (by omega)⟩
  · intro h
    by_contra fail
    obtain ⟨x,hx,hpos,_⟩ := third_root hp fail
    have ht := rootLimit_mem.1.trans_lt hx.1
    obtain ⟨n,hn⟩ := (positive_iff ht).mp hpos
    obtain ⟨m,r,_,_,hr,hl,hg⟩ := h n
    have hx' : x ∈ hit n := ⟨ht,(hx.2.trans last_lt_one).le,hn⟩
    have hl' := (left_no_hit hr.le).mp hl x hx'
    have hh := hg lastLimit ⟨(hl'.trans hx.2).le,last_lt_one.le⟩
    exact ((zero_iff (ht.trans hx.2)).mp lastLimit_zero m).not_ge hh.le

end
end Theory.KitaevCut.InverseMoment
