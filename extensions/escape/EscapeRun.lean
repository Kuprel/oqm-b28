import EscapeEdge

/-! An exponential weight gives a drift of at least 1/20 before the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def score (b : Site n) (u : Config n) : ℝ := (9/10 : ℝ)^front b u

theorem score_pos (b : Site n) (u : Config n) : 0 < score b u := by
  unfold score
  positivity

theorem ahead (b : Site n) (h : front b u + k ≤ front b v) :
    score b v ≤ score b u * (9/10 : ℝ)^k := by
  rw [score,score,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem behind (b : Site n) (h : front b u ≤ front b v + k) :
    score b v * (9/10 : ℝ)^k ≤ score b u := by
  rw [score,score,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

def credit (b : Site n) (u : Config n) (i j : Site n) : ℝ :=
  if i = j+1 ∧ u.1 j = 0 then score b u / 10 else 0

theorem decrease (b i : Site n) (hi : u.1 i = 0) (he : pos b i = front b u)
    (hc : front b u ≤ n) (j : Site n) :
    score b (go u j) + credit b u i j + (if i = j then 19/100 * score b u else 0) ≤
    score b u + credit b u i (j+1) + (if i = j+1+1 then 7/50 * score b u else 0) := by
  obtain ⟨h1,h2,h3⟩ := two_hits j
  have h0 := score_pos b u
  by_cases hij : i = j
  · subst i
    simp only [credit,h1.symm,h2.symm,false_and,ite_false,ite_true]
    linarith [ahead b (jump b j hi he hc)]
  rw [ite_eq_right hij]
  by_cases hip : i = j+1
  · subst i
    simp only [credit,h3.symm,false_and,true_and,ite_false]
    by_cases hp : u.1 j = 0
    · rw [ite_eq_left hp]
      linarith [ahead b (step b j hp he hc)]
    · rw [ite_eq_right hp,go,ite_eq_right hp]
  rw [credit,ite_eq_right (fun h => hip h.1)]
  by_cases his : i = j+1+1
  · subst i
    simp only [credit,true_and,ite_true]
    by_cases hp : u.1 (j+1) = 0
    · rw [ite_eq_left hp]
      linarith [behind b (retract b j u)]
    · rw [ite_eq_right hp]
      linarith [behind b (retract_one b j hp he)]
  rw [ite_eq_right his,credit,ite_eq_right (fun h => his h.1)]
  have ht := before b _ _ ((spared u i j hip his).trans hi)
  have hr := ahead b (k:=0) (show front b u + 0 ≤ front b (go u j) by omega)
  linarith

end
end Theory.KitaevPauli.Ring.Escape
