import InsetRotorTest

/-!
# The ordered auxiliary system and its numerical image
-/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Metal Matrix Board Ends Ends.Line KitaevCheck Coef

abbrev Core := Fin 83 ⊕ Fin 5
abbrev Keys (m : ℕ) := Core ⊕ Fin m
def layout (m : ℕ) : Frame (Keys m) := ((Frame.ord 83).plus (Frame.ord 5)).plus (Frame.ord m)
noncomputable section
def engine (a : Rotor) (m : ℕ) : Basis (Keys m) where
  initial := Coef.mat (layout m) Frame.single (fun i _ => a.start i)
  trans d := Coef.mat (layout m) (layout m) (a.auxStep d)
  tag i := polarity (a.grade ((layout m).val i))
  read := 0
def T (a : Rotor) (n m : ℕ) := Coef.mat (Frame.ord n) (layout m) a.read

variable {a : Rotor} {n m k : ℕ} {c : Relay} {f : Motion}

theorem Checked.atStep (h : a.Checked f c n k) (d : Bool) (i : ℕ) (hi : i < k) :
    checkRaw k radius (c.B d) i = true ∧ ∀ j < k,
    (a.auxStep d i j).near ((slab k (c.B d)).cell i j) = true ∧
    (a.auxStep d i j).grade (a.grade i) (d ^^ a.grade j) = true := by
  have ht : a.onStep c k d i = true := by cases d; exact h.zero i hi; exact h.one i hi
  simpa only [onStep,Bool.and_eq_true,every_eq] using ht

theorem Checked.atStart (h : a.Checked f c n k) (i : ℕ) (hi : i < k) :
    (clipped 1 (2^225) f.b i = true ∧ (a.start i).near ((slab 1 f.b).cell i 0) = true) ∧
    (a.start i).grade (a.grade i) false = true := by
  simpa only [onSeed,Bool.and_eq_true] using h.start i hi

theorem Checked.atRead (h : a.Checked f c n k) (i : ℕ) (hi : i < n) :
    clipped k (2^226) f.T i = true ∧ ∀ j < k,
    ((a.read i j).near ((slab k f.T).cell i j) = true ∧
    (a.read i j).grade (a.s.odd i) (!a.grade j) = true) ∧
    ((int (a.s.seed i)).times (a.start j)).near ((slab 1 c.F).cell (i*k+j) 0) = true := by
  simpa only [onRead,Bool.and_eq_true,every_eq] using h.weights i hi

theorem Checked.trans (h : a.Checked f c n (88+m)) (d : Bool) :
    Near (layout m) (layout m) (slab (88+m) (c.B d)) scale
      ((a.engine m).trans d) (1/2^218) := by
  refine (matches_grid (M := a.auxStep d)
    (fit_slab (fun i hi => (h.atStep d i hi).1)) ?_).widen (by norm_num)
  exact fun i hi j hj => ((h.atStep d i hi).2 j hj).1

theorem Checked.seed (h : a.Checked f c n (88+m)) :
    Near (layout m) Frame.single (slab 1 f.b) scale (a.engine m).initial (1/2^223) := by
  refine ⟨clipped_fit (fun i hi => (h.atStart i hi).1.1),scale_pos,fun i j => ?_⟩
  exact accurate.real (a.start _).pos (h.atStart _ ((layout m).bound i)).1.2

theorem Checked.view (h : a.Checked f c n (88+m)) :
    Near (Frame.ord n) (layout m) (slab (88+m) f.T) scale (a.T n m) (1/2^223) :=
  matches_grid (clipped_fit (fun i hi => (h.atRead i hi).1))
    fun i hi j hj => ((h.atRead i hi).2 j hj).1.1

theorem Checked.drive (h : a.Checked f c n (88+m)) (hc : c.Checked n (88+m) 1) :
    Near ((Frame.ord n).times (layout m)) Frame.single (slab 1 c.F) scale
      (bundle fun _ => (a.s.basis n).initial * (a.engine m).initialᵀ) (1/2^202) := by
  refine ⟨hc.f,scale_pos,?_⟩
  rintro ⟨i,j⟩ u
  let k := (layout m).val j
  have hd := accurate.real ((int (a.s.seed i)).times (a.start k)).pos
    (((h.atRead i i.isLt).2 k ((layout m).bound j)).2)
  change |((int (a.s.seed i)).times (a.start k)).val - _| ≤ _ at hd
  rw [val_times,val_int] at hd
  simp only [Matrix.sub_apply,bundle,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_unique,
    transpose_apply]
  exact hd.trans (by norm_num)

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
