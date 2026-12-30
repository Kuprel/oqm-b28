import InsetDefectHalf
import InsetLocalRead

/-!
# Point bounds with explicit dimensions and defect tolerances

The model, the enclosures of its entries, and the local derivative
tests remain hypotheses.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Ends.Automata Galerkin Set KitaevLimit
noncomputable section

def Input (d : ℕ) (e R σ δ : ℝ) (lo hi : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Model E),
    Nonempty (Evidence M d e 1.0125 R σ δ) ∧
    VerifiedAt e 1.01175 lo M.W false ∧ VerifiedAt e 1.0125 hi M.W true

variable {d : ℕ} {e R C σ δ : ℝ} {lo hi : Row}

theorem Input.reduce (h : Input d e R σ δ lo hi) (hr : 0 ≤ R) (hc : R ≤ C)
    (hm : ((4*d+2:ℕ) : ℝ) * δ ≤ σ) : Local e C lo hi := by
  obtain ⟨E,g,u,k,M,⟨a⟩,hl,hh⟩ := h
  refine ⟨E,g,inferInstance,k,M,a.seed,?_,hl,hh⟩
  obtain ⟨he,hs,_,X,hx,hb⟩ := a.test hr hm
  exact ⟨he,hs,hr.trans hc,X,hx,hb.trans (by gcongr)⟩

def Earlier : Prop :=
  Input 962 (647/5000) 5.119e-9 1e-24 2.001e-29 Inset.Point.low Inset.Point.high

def Window : Prop :=
  Input 1115 (12943/100000) 4.562e-9 1e-26 2.001e-33 WindowPoint.low WindowPoint.high

theorem earlier_margin : ((4*962+2:ℕ) : ℝ) * 2.001e-29 ≤ 1e-24 := by norm_num

theorem window_margin : ((4*1115+2:ℕ) : ℝ) * 2.001e-33 ≤ 1e-26 := by norm_num

theorem Earlier.first (h : Earlier) : First :=
  Input.reduce h (by norm_num) (by norm_num) earlier_margin

theorem Window.second (h : Window) : Second :=
  Input.reduce h (by norm_num) (by norm_num) window_margin

theorem Earlier.zero (h : Earlier) : densityE (5000/10647) = 0 := h.first.result.1

theorem Window.result (h : Window) :
    densityE (100000/212943) = 0 ∧
    ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  h.second.result

theorem Window.sites_503 (h : Window) :
    NegativeAt (12943/100000) 502 ∧ (D (12943/100000) 502).det ≠ 0 :=
  h.result.2 502

theorem Window.first_zero (h : Window) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 0.46961 := h.second.first_zero hp

end
end Theory.KitaevCut.Inset.Machine.Defect
