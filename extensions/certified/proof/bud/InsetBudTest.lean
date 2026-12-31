import InsetSpurDir

/-!
# Evaluation of the stationarity condition in the empty column

The projections are assembled before rounding. The factor two
removes the denominator of the gradient in the final check.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Bud
open Board Metal Ends.Line.Rim
open Guard (Rows)

variable (w : Lamp) (x y : Arch) (n : ℕ) (a : Spur) (d : Relay) (H : Rows)

def pull :=
  ((slab n w.lam).scale scale).sub (insertRows x.a.s.vacuum 1 y.n
    (advance x.dim y.n n a.B w.lam))
def cost :=
  ((spin y.n y.n n y.u.D a.F).add
    ((insertRows (3*x.n) x.n y.n (slab n H)).scale scale)).add
    (insertRows (layers x.a.left*x.n) x.k y.n
      (spin y.n y.n n y.f.Y (d.diff n)))
def balance := ((pull w x y n a).scale 2).sub (cost x y n a d H)
def root := snap n (2^264) (scale*2) (balance w x y n a d H) (slab n w.p)
structure Checked : Prop where
  amp : ∀ i < x.dim*y.n, clipped n (2^240) w.lam i = true
  store : ∀ i < y.n, clipped y.n (2^232) y.u.D i = true
  cap : 4*((balance w x y n a d H).cap + scale*2*radius) ≤ radix
  root : ∀ i < x.dim*y.n, root w x y n a d H i = true

end Theory.KitaevCut.Inset.Machine.Iron.Bud
