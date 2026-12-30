import RenewalEndMetric

/-!
# A local test for the two-ended form

The last positivity test is over a linear subspace of three finite
matrices. This includes testing an ambient form with quadratic
penalties for violations of the defining equations of that subspace.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

abbrev Correction (I J : Type) := Matrix I J ℝ → Matrix I J ℝ → Matrix I J ℝ → ℝ

structure Forms (I J : Type) where
  K : Matrix I I ℝ
  D : Matrix I I ℝ
  H : Matrix J J ℝ
  F : Matrix J J ℝ
  base : Matrix J J ℝ
  corr : Correction I J
  γ : ℝ
  δ : ℝ

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable {a : Side I L} {b : Side J R} {f : Forms I J}
variable {r m s g : ℝ} {j : ℕ} {u : Series}

def Forms.lower (f : Forms I J) (x y z : Matrix I J ℝ) :=
  remainder f.D f.K f.F f.H x y z + f.corr x y z

def penalty (a : Side I L) (b : Side J R) (x y z : Matrix I J ℝ) : ℝ :=
  (a.vac * x * b.vacᵀ) () () ^ 2 +
  (∑ i, ∑ j, ((a.drop * x - (a.bit false * y + a.bit true * z)) i j)^2) +
  (∑ i, ∑ j, ((b.drop * xᵀ - (b.bit false * yᵀ + b.bit true * zᵀ)) j i)^2)

def AtBoundary (a : Side I L) (b : Side J R) (f : Forms I J) (s : ℝ) :=
  ∀ x y z, Visible a b s x y z → 0 ≤ f.lower x y z

omit [Fintype L] [Fintype R] in
theorem AtBoundary.of_penalty (t : ℝ) (h : ∀ x y z, Sector a.tag b.tag s x →
    Sector a.tag b.tag s y → Sector a.tag b.tag (-s) z →
    0 ≤ f.lower x y z + t * penalty a b x y z) : AtBoundary a b f s := by
  intro x y z hv
  have hl := hv.before
  have hr := hv.after
  unfold sectionEq at hl hr
  simpa [penalty,hv.vacant,hl,hr] using h x y z hv.center hv.zero hv.one

structure Checks (a : Side I L) (b : Side J R) (f : Forms I J) (m g s : ℝ) : Prop where
  left : Sound a true
  right : Sound b false
  shift : 0 ≤ f.γ
  restore : 0 ≤ f.δ
  rate : g ≤ f.γ * m
  store : f.D.PosSemidef
  before : (test a.ports f.K f.D).PosSemidef
  after : (test b.ports f.H f.F).PosSemidef
  metric : Stores b (f.base - m • unitForm b.vac)
  parity : OffBlock b.tag (f.H + f.δ • unitForm b.vac - f.base)
  ends : AtBoundary a b f s

def evaluate (a : Side I L) (b : Side J R) (f : Forms I J) (j : ℕ) (r : ℝ) (u : Series) :=
  let X := states a b (depth j) (coord r u)
  cost a b j r u (f.K + f.γ • unitForm a.vac) (f.H + f.δ • unitForm b.vac) +
    f.corr (X []) (X [false]) (X [true])

theorem Checks.bound (ht : Checks a b f m g s) (hu : Short j u) (hs : Pure s u)
    (h0 : u [] = 0) (r : ℝ) : g * amp r u ^ 2 ≤ evaluate a b f j r u := by
  have hv := visible ht.left ht.right (hs.weight r) (weighted_stops hu r) (by simp [coord,h0])
  have hm := cost_min_pure ht.left ht.right ht.metric ht.parity hu hs r
  have h := Ends.restore ht.before ht.after ht.store (unit_nn b.vac)
    (states_short a b (depth j) (coord r u)) (states_link ht.left ht.right _ _)
    ht.restore ht.shift hm (ht.ends _ _ _ hv)
  apply le_trans (mul_le_mul_of_nonneg_right ht.rate (sq_nonneg _))
  rw [_root_.mul_assoc]
  exact h

theorem Checks.even (ht : Checks a b f m g 1) (hu : Short j u)
    (hs : Step u) (r : ℝ) : g * amp r u ^ 2 ≤ evaluate a b f j r u :=
  ht.bound hu (by simp [Pure,hs.even]) hs.empty r

theorem Checks.odd (ht : Checks a b f m g (-1)) (hu : Short j u)
    (hs : grade u = -u) (r : ℝ) : g * amp r u ^ 2 ≤ evaluate a b f j r u := by
  have h0 := congrFun hs []
  simp only [grade_nil,Pi.neg_apply] at h0
  exact ht.bound hu (by simp [Pure,hs]) (by linarith) r

end
end Theory.KitaevCut.Renewal.Ends
