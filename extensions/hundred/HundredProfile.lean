import Mathlib

/-! Keep the dependence on the interpolation parameter until both sides of the first cut are known. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Hundred
noncomputable section

structure Profile where
  (E d w ν δ c ν₁ δ₁ c₁ : ℚ)

/-- The endpoints 1/10 and 49/500. -/
def P : Profile :=
  ⟨3150321449971/8796093022208,
   14835329/274877906944,
   -35332750788779/879609302220800,
   894289071139/17592186044416,
   3226795429157/17592186044416,
   99378968190861/8796093022208,
   139844893419/8796093022208,
   77155405069/549755813888,
   5651162229635/1099511627776⟩

def Q₀ : Profile :=
  ⟨3262034339273/8796093022208,
   941941133/17592186044416,
   -3702668156964269/137438953472000000,
   846253360871/17592186044416,
   3096293692505/17592186044416,
   98940157819635/8796093022208,
   66066988017/4398046511104,
   1186684068437/8796093022208,
   22485727761249/4398046511104⟩

def CQ : ℚ := 419068087026104/17592186044416
theorem CQ0 : (0:ℝ) ≤ CQ := by norm_num [CQ]

/-- The first pair only uses a constant intercept, independent of the counts. -/
def first : ℚ := 1004553119159630263/6871947673600000000

def blend (a b L : ℚ) (t : ℝ) : ℝ := (1-t)*a + t*b + t*(1-t)*L
def mulW : ℚ := 801/800*(1/500)^2
def mulN : ℚ := CQ*(1/500)^2
def mulC : ℚ := 870*mulW + 13*(1/500)^2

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

def coupling (t : ℝ) := (1-t)*(1/10)+t*(49/500)

end
end Theory.KitaevCut.Count.Hundred
