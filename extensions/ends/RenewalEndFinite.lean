import RenewalEndMatrix
import RenewalEndPort
import RenewalEndPoint

/-!
# Using ordinary matrices for the local end checks

There are two one-step inequalities on the enlarged spaces, one
right metric test and a symmetric matrix test on the retained
boundary entries. These tests are independent of the input length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

structure Data (I J : Type) where
  a : Basis I
  b : Basis J
  K : Matrix I I ℝ
  D : Matrix I I ℝ
  H : Matrix J J ℝ
  F : Matrix J J ℝ
  base : Matrix J J ℝ
  C : Form I J
  γ : ℝ
  δ : ℝ
  t : ℝ

namespace Data

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def forms (d : Data I J) : Forms I J :=
  ⟨d.K,d.D,d.H,d.F,d.base,diagonal d.C,d.γ,d.δ⟩

def matrix (d : Data I J) (s : ℝ) :=
  table d.a.tag d.b.tag s (adjusted (d.a.side true) (d.b.side false) d.forms d.C d.t)

structure Valid (d : Data I J) (m g s : ℝ) : Prop where
  left : d.a.Valid
  right : d.b.Valid
  shift : 0 ≤ d.γ
  restore : 0 ≤ d.δ
  rate : g ≤ d.γ * m
  store : d.D.PosSemidef
  before : (test d.a.ports d.K d.D).PosSemidef
  after : (test d.b.ports d.H d.F).PosSemidef
  metric : Stores (d.b.side false) (d.base - m • unitForm d.b.read)
  parity : OffBlock d.b.tag (d.H + d.δ • unitForm d.b.read - d.base)
  boundary : (d.matrix s + (d.matrix s)ᵀ).PosSemidef

def total (d : Data I J) (j : ℕ) (r : ℝ) (u : Series) :=
  evaluate (d.a.side true) (d.b.side false) d.forms j r u

def weight (d : Data I J) (j : ℕ) (r : ℝ) (u : Series) :=
  cost (d.a.side true) (d.b.side false) j r u (unitForm d.a.read) d.base

variable {d : Data I J} {m g s r e : ℝ} {u V : Series} {j : ℕ} {c : Row}
variable {A U X Y : Transfer.Symbol} {S : Finset Word}

theorem Valid.checks (h : d.Valid m g s) :
    Checks (d.a.side true) (d.b.side false) d.forms m g s :=
  ⟨Basis.sound h.left true,Basis.sound h.right false,h.shift,h.restore,h.rate,
    h.store,h.before,h.after,h.metric,h.parity,
    AtBoundary.of_matrix d.forms d.C d.t rfl h.boundary⟩

theorem Valid.bound (h : d.Valid m g s) (hu : Short j u) (hs : Pure s u)
    (h0 : u [] = 0) (r : ℝ) : g * amp r u ^ 2 ≤ d.total j r u :=
  h.checks.bound hu hs h0 r

theorem Valid.even (h : d.Valid c.m c.g 1)
    (hmax : Stores (d.b.side false) (c.P • unitForm d.b.read - d.base))
    (hm : ∀ {j : ℕ} {u : Series}, Short j u → pair r (U.act u) u = d.weight j r u)
    (hf : ∀ {j : ℕ} {u : Series}, Short j u → Step u → d.total j r u =
      pair r (A.act u) (derivG e V u) - c.η * pair r (A.act u) (Y.act u)) :
    EvenTest e r V c A U Y :=
  ⟨I,J,Basis.Extra I,Basis.Extra J,inferInstance,inferInstance,inferInstance,inferInstance,
    d.a.side true,d.b.side false,d.forms,h.checks,hmax,hm,hf⟩

theorem Valid.odd (h : d.Valid c.m c.g (-1)) (hx : X.Decay r)
    (hf : ∀ {j : ℕ} {u : Series}, Short j u → grade u = -u → d.total j r u =
      pair r (A.act u) (plus e u + X.act u) + ∑ w ∈ S, Lengths.point r (A.act u) w) :
    OddTestAt e r c A :=
  ⟨I,J,Basis.Extra I,Basis.Extra J,inferInstance,inferInstance,inferInstance,inferInstance,
    d.a.side true,d.b.side false,d.forms,X,S,hx,h.checks,hf⟩

end Data
end
end Theory.KitaevCut.Renewal.Ends
