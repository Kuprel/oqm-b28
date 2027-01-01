import KinkMatrixMaps
import KinkMatrixWeight
import KinkMatrixCore98
import KinkMatrixCore130
import KinkMatrixLeft98
import KinkMatrixLeft130
import KinkMatrixRight98
import KinkMatrixRight130

/-!
# Uniform strict bound on the adjacent weight of a cut root
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}
open KinkWindow
variable {a₀ a₁ : ℤ} {X Y : ZM 4 4}

open Turn

theorem assemble {A B C D : Node 3 5} {E F : Node 5 6}
    (ha : Begin a₀ A) (hb : Begin a₁ B) (hc : Finish a₀ C) (hd : Finish a₁ D)
    (he : Inside a₀ E) (hf : Inside a₁ F)
    (l : Valid 8 leftTarget A B) (r : Valid 8 rightTarget C D) (m : Valid 4 coreTarget E F)
    (ea : A.form = X) (eb : B.form = Y) (ec : C.form = X) (ed : D.form = Y)
    (ee : E.form = X) (ef : F.form = Y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s+t = 1) :
    Local (s*param a₀+t*param a₁) (Q s t X Y) := by
  have h₁ := left_check hs ht hsum ha hb l left_weight
  have h₂ := main_check hs ht hsum he hf m main_weight
  have h₃ := right_check hs ht hsum hc hd r right_weight
  rw [ea,eb] at h₁
  rw [ee,ef] at h₂
  rw [ec,ed] at h₃
  exact ⟨h₁,h₂,h₃⟩


theorem local98 (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1) :
    Local (s*param 98+t*param 130) (Q s t q98 q130) :=
  assemble (X := q98) (Y := q130) layoutL98 layoutL130 layoutR98 layoutR130
    layoutM98 layoutM130 left98Valid right98Valid core98Valid
    rfl rfl rfl rfl rfl rfl hs ht he

theorem local130 (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1) :
    Local (s*param 130+t*param 180) (Q s t q130 q180) :=
  assemble (X := q130) (Y := q180) layoutL130 layoutL180 layoutR130 layoutR180
    layoutM130 layoutM180 left130Valid right130Valid core130Valid
    rfl rfl rfl rfl rfl rfl hs ht he

theorem local_forms (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) : ∃ Q, Local t Q := by
  by_cases h : t ≤ 13 / 100
  · have g := local98 (s := (130-1000*t)/32) (t := (1000*t-98)/32)
      (by linarith) (by linarith) (by ring)
    have e : (130-1000*t)/32*param 98+(1000*t-98)/32*param 130 = t := by
      norm_num [param]
      ring
    rw [e] at g
    exact ⟨_,g⟩
  · have g := local130 (s := (180-1000*t)/50) (t := (1000*t-130)/50)
      (by linarith) (by linarith) (by ring)
    have e : (180-1000*t)/50*param 130+(1000*t-130)/50*param 180 = t := by
      norm_num [param]
      ring
    rw [e] at g
    exact ⟨_,g⟩

theorem adjacent_bound (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) (hn : 3 ≤ n)
    (hu : Good (D t n) u 0) : 3 * blocks adjacent n u < core u := by
  obtain ⟨_,g⟩ := local_forms hl hr
  exact g.bound (by linarith) hn hu

theorem long_negative (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) (hn : 3 ≤ n)
    (hu : Good (D t n) u 0) (hs : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    blocks distant n u < 0 := by
  obtain ⟨_,g⟩ := local_forms hl hr
  exact lt_of_not_ge fun hb => hs.not_gt (KinkWindow.sign g (by linarith) hn hu hb)

end
end Theory.KitaevCut.KinkMatrix
