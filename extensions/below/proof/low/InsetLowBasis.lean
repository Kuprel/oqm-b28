import InsetLowValue

/-!
# Certified small state spaces
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Low
open Metal Board Matrix Ends Ends.Line Ends.Bridge
noncomputable section
variable {f : Low} {s : Shell.Side} {z : Shell.Rect} {n : ℕ} {u : Storage} {c : Relay}

theorem Checked.port (h : f.Checked s z n u c) (hu : u.Checked n) :
    Near (Frame.ord n) (Frame.ord n).extra (u.root n) scale (s.basis n).ports.root
      Storage.fine := by
  refine ⟨hu.fp,scale_pos,?_⟩
  rintro i (_|⟨d,j⟩)
  · have hh := (h.atRow _ i.isLt).1.2
    change |(s.basis n).initial i () - ((u.root n).cell i 0:ℝ)/scale| ≤ _
    rw [hh]
    exact ((h.seed.close i ()).trans (by norm_num [Storage.fine]))
  · change |(s.basis n).trans d i j -
      ((u.root n).cell i (1 + ((if d then 1 else 0)*n+j)):ℝ)/scale| ≤ _
    rw [← Nat.add_assoc,(h.atCell d i j).2]
    exact ((h.trans d).close i j).trans (by norm_num [Storage.fine])

theorem Checked.rep (h : f.Checked s z n u c) (hu : u.Checked n) :
    u.Represents (Frame.ord n) (s.basis n) (s.weighted n+(withZ s z).weighted n)
      Storage.fine :=
  ⟨h.port hu,(h.cost hu).widen (by norm_num [Storage.fine])⟩

theorem Checked.back (h : f.Checked s delta n u c) (hu : u.Checked n) :
    u.Represents (Frame.ord n) (s.basis n) (s.weighted n) Storage.fine := by
  have ht : (withZ s delta).weighted n = 0 := by
    ext; simp [withZ,delta,Shell.Side.weighted]
  simpa only [ht,add_zero] using h.rep hu

theorem Checked.strong (h : f.Checked s z n u c) {g : Hold} (hg : g.Checked c.A n)
    (hn : n ≤ 128) : Strong (s.basis n) :=
  hg.energy (p := Frame.ord n) hn fun d => (h.trans d).widen (by norm_num)

theorem evens (h : Vault.grading s n false) :
    DiagonalBlock (s.basis n).tag (s.weighted n) := by
  intro i j hi
  have hs := h.rule i j hi
  simp only [Shell.Side.basis]
  revert hs
  cases s.odd i <;> cases s.odd j <;> norm_num

theorem odds (h : Vault.grading s n true) :
    OffBlock (s.basis n).tag (s.weighted n) := by
  intro i j hi
  by_contra he
  have hs := h.rule i j he
  simp only [Shell.Side.basis] at hi
  revert hs hi
  cases s.odd i <;> cases s.odd j <;> norm_num

end
end Theory.KitaevCut.Inset.Machine.Iron.Low
