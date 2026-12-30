import InsetShellRound

/-!
# Applying the certified small overlap to a larger expansion
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 600
namespace Theory.KitaevCut.Inset.Machine.Shell.Data
open Ends Matrix Guard KitaevCheck Galerkin Transfer
noncomputable section
variable {D : Data} {v : Minor.ListData}

theorem by_entries {U V : Type} [DecidableEq U] {A : Matrix U U ℝ}
    {B : Matrix V V ℝ} {e : U ≃ V}
    (t : ∀ i j, |A i j - B (e i) (e j) - 1/10^6 * (if i=j then 1 else 0)| ≤ 1/2^40) :
    Minor.Rounded A B e := by
  intro i j
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply]
  exact t i j

theorem sector_entry {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {m : Ends.Model U V} {d : m.Solves} {s : ℝ} (x y : m.Slot s) :
    m.sector d s x y = d.matrix x.val y.val := by rw [Ends.Model.sector,Matrix.submatrix_apply]

theorem source_entry (v : Minor.ListData) (i j : Minor.X) :
    v.source i j = Minor.scaled (Minor.rev 496 (v.e i) j) 98 := by
  rw [Minor.ListData.source,of_apply]

theorem Valid.roundE (h : D.Valid v) :
    Minor.Rounded v.source (D.model.sector h.solves 1) h.source := by
  apply by_entries
  intro i j
  rw [sector_entry,h.gram,source_entry]
  have t := h.nearG (h.encodedX i j)
  have e : (if i.val = j.val then (1:ℝ) else 0) = if i = j then 1 else 0 := by simp only [Fin.val_inj]
  rw [e] at t
  have ep (l : Minor.X) : ((h.source l).val.1.val,(h.source l).val.2.val) = D.code false l := rfl
  rw [ep i,ep j]
  exact t
theorem target_entry (v : Minor.ListData) (i j : Minor.Y) :
    v.target i j = Minor.scaled (elem (v.f i) j) 98 := by
  rw [Minor.ListData.target,of_apply]

theorem Valid.roundF (h : D.Valid v) :
    Minor.Rounded v.target (D.model.sector h.solves (-1)) h.target := by
  apply by_entries
  intro i j
  rw [sector_entry,h.gram,target_entry]
  have t := h.nearG ((h.encodedY i).1 j j.isLt)
  have e : (if i.val = j.val then (1:ℝ) else 0) = if i = j then 1 else 0 := by simp only [Fin.val_inj]
  rw [e] at t
  have ep (l : Minor.Y) : ((h.target l).val.1.val,(h.target l).val.2.val) = D.code true l := rfl
  rw [ep i,ep j]
  exact t

theorem block_entry {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {m : Ends.Model U V} {d : m.Solves} (x : m.Slot (-1)) (y : m.Slot 1) :
    m.block d x y = m.correction x.val y.val -
      finiteCross d.joint m.Y m.data.base x.val y.val := by
  rw [Ends.Model.block,Matrix.submatrix_apply,Matrix.sub_apply]

theorem kd (v : Minor.ListData) (i : Minor.Y) (j : Minor.X) :
    v.delta i j = Minor.scaled (elem (v.k i) j) 120 := by
  rw [Minor.ListData.delta,of_apply]

theorem Valid.roundK (h : D.Valid v) :
    Minor.Box ((D.model.block h.solves).submatrix h.target h.source - v.delta) (1/2^115) := by
  intro i j
  rw [Matrix.sub_apply,Matrix.submatrix_apply,block_entry,h.crossing,kd]
  have hL : h.solves.joint = D.L := rfl
  have hY : D.model.Y = D.left.weighted 26 := rfl
  have hb : D.model.data.base = D.right.weighted 38 := rfl
  rw [hL,hY,hb,h.contact]
  have ep : ((h.target i).val.1.val,(h.target i).val.2.val) = D.code true i := rfl
  have eq : ((h.source j).val.1.val,(h.source j).val.2.val) = D.code false j := rfl
  rw [ep,eq]
  exact h.nearK ((h.encodedY i).2 j j.isLt)

theorem Valid.rounds (h : D.Valid v) : Minor.Rounds v D.model :=
  ⟨h.p.stable,h.q.stable,h.solves,h.source,h.target,h.roundE,h.roundF,h.roundK⟩

theorem Valid.small (h : D.Valid v) (a : Minor.Accepted v) :
    Project.Small D.model 0.05 := a.small h.rounds

theorem by_small {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {k : Ends.Model U V} (z : Project.Small k 0.05) :
    k.FiniteTest 0.05 := by
  obtain ⟨f,_,_,t⟩ := z
  obtain ⟨d,E,F,p,hp,e,l,r,s⟩ := t
  refine ⟨f,d,E,F,e,?_,r,s⟩
  rw [← sub_sub] at l
  simpa only [sub_add_cancel] using l.add (Matrix.PosDef.one.smul hp).posSemidef

theorem Valid.finite (h : D.Valid v) (a : Minor.Accepted v) :
    D.model.FiniteTest 0.05 := by_small (h.small a)

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable {m : Ends.Model U V} {c : Row}
variable {P : Matrix U I ℝ} {Q : Matrix V J ℝ}

theorem Valid.overlap (h : D.Valid v) (a : Minor.Accepted v)
    (hm : m.Valid c) (w : Project.Expansion m D.model P Q) (hd : c.d = 0.05) :
    m.FiniteTest c.d :=
  a.overlap h.rounds hm w hd

end
end Theory.KitaevCut.Inset.Machine.Shell.Data
