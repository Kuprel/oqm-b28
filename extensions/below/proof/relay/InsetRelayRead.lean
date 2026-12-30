import InsetRelayProduct

/-!
# Input bounds for the transfer residuals
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Ends Ends.Line Matrix Board Minor
open Guard (Rows)
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {q : Frame J} {s : Frame N} {r k m n : ℕ}

theorem clipped_fit {V : Rows} (h : ∀ i < m, clipped n k V i = true) :
    Fits m n (slab n V) := by
  apply fit_slab
  intro i hi
  have he := h i hi
  rw [clipped,Bool.and_eq_true] at he
  exact he.1

theorem clipped_box {V : Rows} (h : ∀ i < p.n, clipped q.n k V i = true)
    (hk : 0 < k) (hr : 4*k ≤ radix) :
    Box ((slab q.n V).mat p q scale) ((k:ℝ)/scale) := by
  apply bounded
  refine (clipped_fit h).checked hk hr (by change 4*radius ≤ radix; decide) ?_
  intro i hi
  have he := h i hi
  rw [clipped,Bool.and_eq_true] at he
  exact he.2

namespace Relay
variable {c : Relay}

theorem Checked.a (g : c.Checked r m n) (d : Bool) (i : ℕ) (hi : i < r) :
    clipped r (2^226) (c.A d) i = true := by
  have hh := g.left i hi
  rw [rowsA,Bool.and_eq_true] at hh
  cases d
  · exact hh.1
  · exact hh.2

theorem Checked.b (g : c.Checked r m n) (d : Bool) (i : ℕ) (hi : i < m) :
    clipped m (2^226) (c.B d) i = true := by
  have hh := g.right i hi
  rw [rowsB,Bool.and_eq_true] at hh
  cases d
  · exact hh.1
  · exact hh.2

theorem Checked.read (g : c.Checked r m n) (i : ℕ) (hi : i < r*m) :
    ((clipped n (2^236) c.X i = true ∧ checkRaw n radius c.F i = true) ∧
      clipped n (2^236) (c.Y false) i = true) ∧ clipped n (2^236) (c.Y true) i = true := by
  simpa only [Relay.inputs,Bool.and_eq_true] using g.inputs i hi

theorem Checked.f (g : c.Checked r m n) : Fits (r*m) n (slab n c.F) :=
  fit_slab (fun _ hi => (g.read _ hi).1.1.2)

theorem Checked.x (g : c.Checked r m n) (i : ℕ) (hi : i < r*m) :
    clipped n (2^236) c.X i = true := (g.read _ hi).1.1.1

theorem Checked.y (g : c.Checked r m n) (d : Bool) (i : ℕ) (hi : i < r*m) :
    clipped n (2^236) (c.Y d) i = true := by
  cases d
  · exact (g.read _ hi).1.2
  · exact (g.read _ hi).2

theorem Checked.smallA (g : c.Checked p.n m n) (d : Bool) :
    Box ((slab p.n (c.A d)).mat p p scale) 4 :=
  (clipped_box (p := p) (q := p) (g.a d) (by decide) (by decide)).weaken (by norm_num [scale])

theorem Checked.smallB (g : c.Checked r q.n n) (d : Bool) :
    Box ((slab q.n (c.B d)).mat q q scale) 4 :=
  (clipped_box (p := q) (q := q) (g.b d) (by decide) (by decide)).weaken (by norm_num [scale])

theorem Checked.smallX (g : c.Checked p.n q.n s.n) :
    Box ((slab s.n c.X).mat (p.times q) s scale) 4096 :=
  (clipped_box (p := p.times q) (q := s) g.x (by decide) (by decide)).weaken (by norm_num [scale])

theorem Checked.smallY (g : c.Checked p.n q.n s.n) (d : Bool) :
    Box ((slab s.n (c.Y d)).mat (p.times q) s scale) 4096 :=
  (clipped_box (p := p.times q) (q := s) (g.y d) (by decide) (by decide)).weaken (by norm_num [scale])

def value (c : Relay) (p : Frame I) (q : Frame J) (s : Frame N) :=
  slice ((slab s.n c.X).mat (p.times q) s scale)

theorem Checked.exact (g : c.Checked p.n q.n s.n) :
    Near (p.times q) s (slab s.n c.X) scale (bundle (c.value p q s)) 0 :=
  Near.pure (clipped_fit g.x) scale_pos

end Relay
end
end Theory.KitaevCut.Inset.Machine.Iron.Metal
