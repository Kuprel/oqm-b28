import InsetStrictGainLift

/-!
# A finite sufficient test for the change of derivative
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage (eps)
open Guard Ends.Automata
noncomputable section

structure Evidence (J : Joint) (r t : Rate) (L : Data) (D : Bool → Data) : Prop where
  rad : t.rad = r.rad
  top : r.rad ≤ 1.0125
  l : 0 ≤ r.limit
  u : 0 ≤ t.limit
  left : Certified J.d (J.d+3) L
  right : ∀ f, Certified J.d (J.d+2) (D f)
  first : L.start = L.current
  second : L.stop = L.current
  zero : ∀ f, (D f).start = (D false).current
  one : ∀ f, (D f).stop = (D true).current
  checkL : Inspected ⟨J,r,true,false⟩ L
  checkR : ∀ f, Inspected ⟨J,t,false,f⟩ (D f)

namespace Evidence
variable {J : Joint} {r t : Rate} {L : Data} {D : Bool → Data} (a : Evidence J r t L D)
variable {U V : Proposal} (h : Accepted J.w.s J.n U) (g : Accepted J.v.s J.m V)
variable (hz : StrictRun.Checked J.w.s J.n J.w.t) (hv : J.v.Valid J.m) (hb : StrictStorage.Ready J.w J.n)

include a hz hv hb

theorem gains : Tree.Gains (Joint.model (J := J) h g) eps r.rad (r.limit + t.limit) := by
  have hr : 1 < r.rad := a.checkL.good.low
  have hw := Joint.works (J := J) h g hr a.top
  have he := Joint.resolved (J := J) h g
  let c := Joint.charts (J := J) h g hv
  have hx := Joint.aligned h g hz hv hb
  refine ⟨hr,hw,he,r.limit,t.limit,c.treeL L.current r.rad,
    c.treeR (fun i => (D i).current) r.rad,a.l,a.u,le_rfl,?_,?_⟩
  · exact c.left a.left a.first a.second (fitLeft hx a.checkL)
  · apply c.right a.right a.zero a.one
    intro i
    have ha := fitRight i hx (a.checkR i)
    rw [a.rad] at ha
    exact ha

include h g in
theorem change : SmallChange eps r.rad (r.limit+t.limit)
    (J.w.s.W J.n eps) (J.v.s.W J.m (J.v.weight J.m)) := by
  have ha := a.gains h g hz hv hb
  apply change_of_test ha (h.runs eps).start (g.runs (J.v.weight J.m)).start
  exact (has_witness _ _).mpr (Joint.represented (J := J) h g)

end Evidence
end
end Theory.KitaevCut.Inset.Machine.StrictGain
