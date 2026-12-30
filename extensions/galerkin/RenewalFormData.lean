import RenewalEndpoint

/-!
# Matrix-form criteria for the point and the interval

All inverse and solvability statements are now conclusions. The inputs
include the residual, the finite-support form inequalities, multiplier
and perturbation bounds, and first moments of length transfers.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open KitaevLimit Set
noncomputable section

def Forms (e R : ℝ) (a b : Row) : Prop :=
  ∃ (W : Series) (Φ Ψ : Series → Series), grade W = W ∧ W [] = e/2 ∧
    Weighted 1.01325 W ∧ AtMost 1.01325 R (G e W) ∧
    Endpoint e 1.0125 W a Φ ∧ Upper e 1.01325 W b Ψ

theorem Forms.witness {e R M N : ℝ} {a b : Row} (h : Forms e R a b)
    (he : e ∈ Icc (0:ℝ) 1) (ha : Ready a M) (hb : Ready b N) :
    Storage.Witness e M N R := by
  obtain ⟨W,Φ,Ψ,hp,h0,hw,hr,hl,hu⟩ := h
  exact ⟨W,hp,h0,hw,hr,hl.lower (by norm_num) ha, hu.lower (by norm_num) hb,
    hu.solve (by norm_num) hb he hp hw⟩

def low (ρ : ℝ) : Row :=
  ⟨0.54,1.48,0.15,0.00068,0.009*0.54-390*ρ,0.00070+0.00075+202*ρ⟩

def high (ρ : ℝ) : Row :=
  ⟨0.55,1.48,0.01,0.00112,0.0165*0.55-390*ρ,0.001095+0.00115+202*ρ⟩

def width : ℝ := 1/2000000

theorem ready_point : Ready (low 0) 700 ∧ Ready (high 0) 350 := by
  constructor <;> constructor <;> norm_num [low, high, Row.cost, Row.mu]

theorem ready_interval : Ready (low width) 780 ∧ Ready (high width) 360 := by
  constructor <;> constructor <;> norm_num [low, high, Row.cost, Row.mu, width]

def Point : Prop := Forms (6383/50000) 0.0000000109 (low 0) (high 0)

theorem point_zero (h : Point) : densityE (50000/106383) = 0 :=
  Storage.point_zero (Forms.witness h (by norm_num) ready_point.1 ready_point.2)

def Family : Prop :=
  ∀ e ∈ Icc (6/47:ℝ) (255321/2000000), Forms e 0.00000000956 (low width) (high width)

theorem Family.witnesses (h : Family) : Storage.Family := by
  intro e he
  apply (h e he).witness _ ready_interval.1 ready_interval.2
  constructor <;> linarith [he.1,he.2]

theorem zero (h : Family) : ShortInterval.ZeroInterval :=
  Storage.zero h.witnesses

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Family) : p ≤ 2000000/4255321 ∧ p < 47/100 :=
  Storage.first_zero hp h.witnesses

theorem all_sizes (h : Family) {e : ℝ} (he : e ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 :=
  Storage.all_sizes h.witnesses he n

theorem sites_503 (h : Family) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 :=
  Storage.sites_503 h.witnesses

theorem largest (h : Family) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n :=
  Storage.largest h.witnesses n

end
end Theory.KitaevCut.Renewal.Galerkin
