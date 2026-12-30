import InsetStrictGainTrees
import InsetStrictGainJoint

/-!
# Transport of both quadratic forms to the word trees
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage (eps)
open Guard (Rows)
open _root_.Theory.KitaevCut.Inset.Tree (leftColumn rightColumn)
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {M : Model E}
  {d : ℕ} {x : Exact d} {r l : ℝ}
namespace Charts
variable (c : Charts M x) {hr : 1 < r} {hs : M.Stable r} {he : M.Ends}

theorem read_left (v : Column E) :
    (leftColumn hr hs he).read v [] = x.a ⬝ᵥ c.col v := by
  change v M.a = _
  rw [c.eval M.a v,c.a]

include c in
theorem nil_left : M.W [] = x.mass := by
  change M.b M.a = _
  rw [c.eval M.a M.b,c.a,c.b]
  rfl

theorem read_right (v : E) :
    (rightColumn hr hs he).read v [] = c.row v ⬝ᵥ x.b := by
  change M.b v = _
  rw [c.eval v M.b,c.b]

theorem step_left (v : Column E) (h k s t : ℝ) :
    c.col (Tree.leftUpdate (leftColumn hr hs he) eps v h k s (s-t)) =
      x.nextL (c.col v) h k s t := by
  change c.col ((M.T true).dualMap v + eps • (s • M.b - (s-t) • M.q) -
    (2*h) • (M.T true).dualMap M.b - (2*k) • M.b) = _
  simp only [map_sub,map_add,map_smul,c.nextCol,c.b,c.q,Exact.nextL,Exact.u]

theorem step_right (i : Bool) (v : E) (s t : ℝ) :
    c.row (Tree.rightUpdate (rightColumn hr hs he) eps i v s (s-t)) =
      x.nextR (c.row v) s t i := by
  change c.row (M.T true v + eps • ((s-t) • M.p - s • M.a) -
    (2*(if i then s-t else 0)) • M.a) = _
  simp only [map_sub,map_add,map_smul,c.nextRow,c.a,c.p,Exact.nextR]

def treeL (c : Charts M x) (S : Rows) (r : ℝ) (v : Column E) := priceL S r (c.col v)
def treeR (c : Charts M x) (S : Bool → Rows) (r : ℝ) (f : Bool) (v : E) :=
  priceR (S f) r (c.row v)

theorem left {L : Data} (a : Certified d (d+3) L)
    (h₀ : L.start = L.current) (h₁ : L.stop = L.current)
    (hp : Fits (d+3) L (inDir (d+2) r l) (x.outL r)
      (mirror (x.AL r)) (mirror (x.BL r))) :
    Tree.LeftTest (leftColumn hr hs he) eps r l (c.treeL L.current r) := by
  constructor
  · intro s
    rw [treeL,map_zero]
    exact a.emptyL h₀ _ _
  · exact fun v => a.finalL _ _
  intro v h k s t z
  rw [c.read_left,c.nil_left]
  unfold treeL
  rw [c.step_left]
  change _ + r^2 * (priceL L.current r (c.col ((M.T false).dualMap v)) 0 (s-t) t + _) - _ ≤ _
  rw [c.nextCol]
  exact a.actionL (by linarith) h₀ h₁ hp _ _ _ _ _ _

theorem right {D : Bool → Data} (a : ∀ f, Certified d (d+2) (D f))
    (h₀ : ∀ i, (D i).start = (D false).current)
    (h₁ : ∀ i, (D i).stop = (D true).current)
    (hp : ∀ i, Fits (d+2) (D i) (inDir (d+1) r l) x.outR
      (mirror (x.AR r)) (mirror (x.BR r i))) :
    Tree.RightTest (rightColumn hr hs he) eps r l (c.treeR (fun i => (D i).current) r) := by
  constructor
  · intro s
    rw [treeR,map_zero]
    exact (a false).emptyR (h₀ false) _ _
  · exact fun i v => (a i).finalR _ _
  intro i v h s t z
  rw [c.read_right]
  unfold treeR
  rw [c.step_right]
  have hi := (a i).actionR (by linarith : 0 < r) i (hp i) (c.row v) h s t z
  rw [h₀,h₁] at hi
  change _ + r^2 * (priceR (D false).current r (c.row (M.T false v - (2*h) • M.a)) 0 t + _) - _ ≤ _
  rw [map_sub,map_smul,c.nextRow,c.a]
  exact hi

end Charts
end
end Theory.KitaevCut.Inset.Machine.StrictGain
