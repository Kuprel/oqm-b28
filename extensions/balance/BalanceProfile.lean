import Mathlib
import LiftRange

/-! Keep the dependence on the interpolation parameter until both sides of the first cut are known. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Balance
noncomputable section

structure Profile where
  (E d w ν δ c ν₁ δ₁ c₁ : ℚ)

/-- The endpoints 101/1000 and 1/10. -/
def P : Profile :=
  ⟨6233425684537/17592186044416,
   1042574415/17592186044416,
   -8782755380799047/274877906944000000,
   918758832687/17592186044416,
   1646368048677/8796093022208,
   99601728484511/8796093022208,
   287684317319/17592186044416,
   2517489033309/17592186044416,
   22664628681647/4398046511104⟩

def Q₀ : Profile :=
  ⟨3150321449971/8796093022208,
   14835329/274877906944,
   -35332750788779/879609302220800,
   894289071139/17592186044416,
   3226795429157/17592186044416,
   99378968190861/8796093022208,
   139844893419/8796093022208,
   77155405069/549755813888,
   5651162229635/1099511627776⟩

def CQ : ℚ := 419068087026104/17592186044416
theorem CQ0 : (0:ℝ) ≤ CQ := by norm_num [CQ]

/-- The first pair only uses a constant intercept, independent of the counts. -/
def first : ℚ := 15267569199358592547/109951162777600000000

def blend (a b L : ℚ) (t : ℝ) : ℝ := (1-t)*a + t*b + t*(1-t)*L
def mulW : ℚ := 801/800*(1/1000)^2
def mulN : ℚ := CQ*(1/1000)^2
def mulC : ℚ := 870*mulW + 13*(1/1000)^2

def energyAt := blend P.E Q₀.E 0
def shiftAt := blend P.d Q₀.d mulW
def costAt := blend P.w Q₀.w mulC
def nuq := blend P.ν Q₀.ν mulN
def dnu := blend P.δ Q₀.δ 0
def cQ := blend P.c Q₀.c (18*mulN)
def nuq₁ := blend P.ν₁ Q₀.ν₁ mulN
def dnu₁ := blend P.δ₁ Q₀.δ₁ 0
def cQ₁ := blend P.c₁ Q₀.c₁ (19*mulN)

variable {t : ℝ}

def fraction : ℚ := 1/8
def initial : ℚ := fraction*P.E + (1-fraction)*Q₀.E

def sliceOK (A B L : ℚ) : Prop :=
  Lift.quadOK (fraction*A + (1-fraction)*B - L*fraction*(1-fraction)) B (L*fraction^2)
instance (A B L : ℚ) : Decidable (sliceOK A B L) := by unfold sliceOK; infer_instance

theorem sliceOK.real {A B L : ℚ} (h : sliceOK A B L)
    (start : (1:ℝ)-fraction ≤ t) (t1 : t ≤ 1) :
    (L:ℝ)*(t*(1-t)) ≤ (1-t)*A + t*B := by
  have hh := Lift.quadOK.real h (t := (t-(1-fraction))/fraction)
    (by exact div_nonneg (by linarith) (by norm_num [fraction]))
    (by rw [div_le_iff₀ (by norm_num [fraction] : (0:ℝ) < fraction)]; linarith)
  norm_num [fraction] at hh
  linarith only [hh]

theorem initial_le (start : (1:ℝ)-fraction ≤ t) : (initial:ℝ) ≤ energyAt t := by
  have h : (P.E:ℝ) ≤ Q₀.E := by exact_mod_cast (show P.E ≤ Q₀.E by decide +kernel)
  unfold initial energyAt blend
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr start)]

theorem energyFloor (t0 : 0 ≤ t) : (P.E:ℝ) ≤ energyAt t := by
  have h : (P.E:ℝ) ≤ Q₀.E := by exact_mod_cast (show P.E ≤ Q₀.E by decide +kernel)
  rw [energyAt, blend]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h t0]

theorem shift0 (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 ≤ shiftAt t := by
  have u : 0 ≤ 1-t := by linarith
  have a : (0:ℝ) ≤ P.d := by exact_mod_cast (show 0 ≤ P.d by decide +kernel)
  have b : (0:ℝ) ≤ Q₀.d := by exact_mod_cast (show 0 ≤ Q₀.d by decide +kernel)
  have c : (0:ℝ) ≤ mulW := by norm_num [mulW]
  rw [shiftAt, blend]
  positivity

def coupling (t : ℝ) := (1-t)*(101/1000)+t*(1/10)

end
end Theory.KitaevCut.Count.Balance
