import RenewalTreeStorage

/-!
# Obtaining both column systems from one finite model

Read a model from the right by carrying a column. To read the reversed
series from the right, carry a row instead. The two zero-run columns
are the solutions of the two linear systems in the residual check.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {M : Machine.Model E} {r : ℝ}

def onColumn (M : Machine.Model E) : Machine.Column E →ₗ[ℝ] Series where
  toFun := M.read M.a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def onRow (M : Machine.Model E) : E →ₗ[ℝ] Series where
  toFun := fun z => reflected (M.read z M.b)
  map_add' := by intro x y; rw [M.read_add]; rfl
  map_smul' := by intro c x; rw [M.read_smul]; rfl

def leftColumn (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) :
    Column (Machine.Column E) M.W where
  read := onColumn M
  step := fun i => (M.T i).dualMap
  b := M.b
  q := M.q
  start := rfl
  zeros := (Machine.Model.right_sum hr hs he).symm
  shift := by
    intro i c
    funext w
    change M.read M.a (c.comp (M.T i)) w = M.read M.a c (w++[i])
    rw [Machine.Model.read, Machine.Model.read, Machine.series, Machine.series,
      Machine.walk_append]
    rfl

def rightColumn (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) :
    Column E (reflected M.W) where
  read := onRow M
  step := M.T
  b := M.a
  q := M.p
  start := rfl
  zeros := by
    change reflected (M.read M.p M.b) = _
    rw [← Machine.Model.left_sum hr hs he]
    funext w
    change leftRun M.W w.reverse = _
    simpa only [List.reverse_reverse] using (Storage.reflected_run M.W w.reverse).symm
  shift := by
    intro i z
    funext w
    change M.read (M.T i z) M.b w.reverse = M.read z M.b (w++[i]).reverse
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rfl

end
end Theory.KitaevCut.Renewal.Tree
