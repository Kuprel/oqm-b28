import RenewalTaper

/-!
# Finite trial spaces

A square map on the even words off the empty word is onto as soon
as the tested equation bounds every candidate by the size of its
datum. The test operator is needed only on the weighted space.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Filter Topology Lengths Finset
noncomputable section

def grid (j : ℕ) : Finset Word :=
  (levels (range (depth j))).filter fun w => sign w = 1 ∧ w ≠ []

@[simp] theorem mem_grid {j : ℕ} {w : Word} :
    w ∈ grid j ↔ w.length < depth j ∧ sign w = 1 ∧ w ≠ [] := by
  simp [grid]

abbrev Coordinates (j : ℕ) := ↥(grid j) → ℝ

def extend (j : ℕ) (x : Coordinates j) : Series := fun w =>
  if h : w ∈ grid j then x ⟨w,h⟩ else 0

def read (j : ℕ) (u : Series) : Coordinates j := fun w => u w.val

variable {r e M c : ℝ} {W u v : Series} {j : ℕ} {x y : Coordinates j}

theorem extend_short (x : Coordinates j) : Short j (extend j x) := by
  intro w hw
  simp [extend, not_lt_of_ge hw]

theorem extend_step (x : Coordinates j) : Step (extend j x) := by
  refine ⟨?_, by simp [extend]⟩
  funext w
  by_cases h : w ∈ grid j
  · simp [grade, (mem_grid.mp h).2.1]
  · simp [grade, extend, h]

theorem extend_add (x y : Coordinates j) :
    extend j (x+y) = extend j x + extend j y := by
  funext w
  by_cases h : w ∈ grid j <;> simp [extend, h]

theorem extend_smul (a : ℝ) (x : Coordinates j) :
    extend j (a • x) = a • extend j x := by
  funext w
  by_cases h : w ∈ grid j <;> simp [extend, h]

theorem read_extend (x : Coordinates j) : read j (extend j x) = x := by
  funext w
  simp [read, extend, w.property]

theorem test_trim_zero (hv : Step v) (h : read j v = 0) : trim j v = 0 := by
  funext w
  by_cases hw : depth j ≤ w.length
  · exact trim_short _ _ _ hw
  by_cases hm : w ∈ grid j
  · have hh : v w = 0 := congrFun h ⟨w,hm⟩
    simp [trim, hh]
  by_cases he : w = []
  · simp [he, trim, hv.empty]
  have hs : sign w ≠ 1 := fun eq => hm (mem_grid.mpr ⟨lt_of_not_ge hw, eq, he⟩)
  have hg : sign w * v w = v w := congrFun hv.even w
  have hz : v w = 0 := (mul_eq_zero.mp (show (sign w - 1)* v w = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hs)
  simp [trim, hz]

/-- The test operator maps odd data to the even test space. -/
structure Tests (r : ℝ) (Φ : Series → Series) : Prop where
  add : ∀ {u v}, Weighted r u → Weighted r v → Φ (u+v) = Φ u + Φ v
  smul : ∀ (a : ℝ) {u}, Weighted r u → Φ (a • u) = a • Φ u
  step : ∀ {u}, Weighted r u → grade u = -u → Step (Φ u)

/-- The even inequality, expressed as a bound for all finite tested equations. -/
def Even (e r M : ℝ) (W : Series) (Φ : Series → Series) : Prop :=
  ∀ {j : ℕ} {u h : Series} {c : ℝ}, Short j u → Step u → AtMost r c h →
    read j (Φ (h + derivG e W u)) = 0 → AtMost r (M*c) u

def OnFinite (e r : ℝ) (W : Series) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → Step u → Weighted r (derivG e W u)

variable {Φ : Series → Series}

/-- The equations have the same number of test functions and unknowns. -/
def equations (e : ℝ) (hr : 1 < r) (ht : Tests r Φ) (hf : OnFinite e r W)
    (j : ℕ) : Coordinates j →ₗ[ℝ] Coordinates j where
  toFun x := read j (Φ (derivG e W (extend j x)))
  map_add' x y := by
    rw [extend_add, derivG_add e W (((extend_short x).weighted r).decay hr)
      (((extend_short y).weighted r).decay hr),
      ht.add (hf (extend_short x) (extend_step _)) (hf (extend_short y) (extend_step _))]
    rfl
  map_smul' a x := by
    rw [extend_smul, derivG_smul, ht.smul a (hf (extend_short x) (extend_step _))]
    rfl

theorem finite_solve (hr : 1 < r) (hw : grade W = W) (ht : Tests r Φ)
    (hf : OnFinite e r W) (he : Even e r M W Φ)
    {h : Series} (ho : grade h = -h) (hb : AtMost r c h) (j : ℕ) :
    ∃ u, Short j u ∧ Step u ∧ AtMost r (M*c) u ∧
      trim j (Φ (h + derivG e W u)) = 0 := by
  let F := equations e hr ht hf j
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have h0 : read j (Φ (0 + derivG e W (extend j x))) = 0 := by
      rw [zero_add]; exact hx
    have hu := he (extend_short x) (extend_step x) (AtMost.zero r le_rfl) h0
    rw [show M*0 = 0 by simp] at hu
    rw [← read_extend x, ball_zero hr hu]
    rfl
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) (-read j (Φ h))
  let u := extend j x
  have su : Short j u := extend_short x
  have pu : Step u := extend_step x
  have wu := hf su pu
  have eq : read j (Φ (h + derivG e W u)) = 0 := by
    rw [ht.add hb.weighted wu]
    change read j (Φ h) + F x = 0
    rw [hx, add_neg_cancel]
  refine ⟨u,su,pu,he su pu hb eq, test_trim_zero (ht.step
    (hb.weighted.add wu (by linarith)) ?_) eq⟩
  rw [grade_add, ho, derivG_odd e hw pu, neg_add]

end
end Theory.KitaevCut.Renewal.Galerkin
