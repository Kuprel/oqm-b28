import CrownTile
import HundredBracket

/-!
# Joining the four intervals to the known zero set
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Crown
open Set MeasureTheory KitaevLimit
noncomputable section

theorem last : Tile 0.476191 (1/2) 0 0 := by
  have h (x : ℝ) (hx : x ∈ Icc 0.476191 (1/2:ℝ)) : densityE x = 0 :=
    Count.Hundred.zero (by linarith only [hx.1]) hx.2
  refine ⟨by norm_num, le_rfl, by norm_num, fun x hx => (h x hx).le, ?_⟩
  have hz : Set.EqOn densityE (fun _ => 0) (uIcc 0.476191 (1/2:ℝ)) := by
    rw [uIcc_of_le (by norm_num)]
    exact fun x hx => h x hx
  rw [intervalIntegral.integral_congr hz]
  simp

structure Records : Prop where
  a : Tile 0.46088063 0.464 (13129711/10^13) (3655738087/(5*10^18))
  b : Tile 0.464 0.467 (4913/(25*10^11)) (17591623/10^19)
  c : Tile 0.467 0.47 (6783/10^13) (6928483/10^19)
  d : Tile 0.47 0.476191 (2161/(5*10^12)) (8810299/10^19)

theorem Records.four (s : Records) : Tile 0.47 (1/2) (2161/(5*10^12)) (8810299/10^19) :=
  s.d.join (last.extend (by norm_num) le_rfl) (by norm_num)

theorem Records.three (s : Records) : Tile 0.467 (1/2) (6783/10^13) (15738782/10^19) :=
  s.c.join (s.four.extend (by norm_num) le_rfl) (by norm_num)

theorem Records.two (s : Records) : Tile 0.464 (1/2) (4913/(25*10^11)) (33330405/10^19) :=
  s.b.join (s.three.extend (by norm_num) le_rfl) (by norm_num)

theorem Records.one (s : Records) :
    Tile 0.46088063 (1/2) (13129711/10^13) (7344806579/10^19) :=
  s.a.join (s.two.extend (by norm_num) le_rfl) (by norm_num)

/-- The first zero can lie anywhere relative to the trial segments. -/
theorem Records.after (s : Records) {p : ℝ} (hp : 0.460135 ≤ p) (hp' : p ≤ 1/2)
    (hz : densityE p = 0) :
    Tile p (1/2) (13129711/10^13) (5304020719/(5*10^18)) := by
  rcases le_total p 0.46088063 with g | g
  · have t : Tile p 0.46088063 (13129711/10^13) (3263234859/10^19) :=
      start (by norm_num) hp hz g (by norm_num) (by norm_num) (by norm_num)
    exact t.join s.one (by norm_num)
  exact (s.one.restrict ⟨g,hp'⟩).extend le_rfl (by norm_num)

end
end Theory.KitaevCut.Trial.Crown
