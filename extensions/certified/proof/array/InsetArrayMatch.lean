import InsetArrayShort

/-!
# Matching the two coefficients to the checked storage matrices
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Block
open Ends Ends.Line Matrix Minor
noncomputable section

structure Matches (b : Block) (u v : Storage) (m n j : ℕ) : Prop where
  cost : ∀ i < m, decide (b.D i = u.D i) = true
  form : ∀ i < width n, b.rescale v n j i = true

variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {r : Frame J} {s : Frame N} {b : Block} {u v : Storage} {m n j : ℕ}

theorem Matches.exact (h : b.Matches u v p.n r.n j) (g : b.Checked p.n (width r.n) n) :
    Near p p (slab p.n b.D) scale (u.held p) 0 := by
  have hd : u.held p = (slab p.n b.D).mat p p scale := by
    ext i k
    have he := of_decide_eq_true (h.cost _ (p.bound i))
    simp only [Storage.held,Storage.store,slab,Board.mat,Board.raw,of_apply,he]
  rw [hd]
  exact Near.pure g.fd scale_pos

theorem Matches.bound [DecidableEq J] {a : Basis J} {Q : Matrix J J ℝ}
    (h : b.Matches u v p.n r.n j) (g : b.Checked p.n (width r.n) s.n)
    (hv : v.Checked r.n) (hr : r.n ≤ 40) (hp : p.n ≤ 320)
    (hj : j ≤ 100000) (ha : v.Represents r a Q Storage.fine) (hs : Qᵀ = Q) :
    let Y := fun t => u.held p * b.witness p r.extra s t *
      shortened (((j:ℝ)/100000) • test a.ports Q (v.held r))
    Box (bundle Y - bundle (b.target p r.extra s)) (1/2^90) ∧
    Near s s (slab s.n b.G) scale (paired (b.witness p r.extra s) Y) (1/2^51) := by
  have hu : width r.n ≤ 81 := by unfold width; omega
  have hm : p.n * width r.n ≤ 32768 :=
    le_trans (Nat.mul_le_mul hp hu) (by decide)
  exact Checked.output (s := s) g (show 0 < width r.n by unfold width; omega)
    (by change width r.n ≤ 128; omega) (by omega) hm
    (h.exact g) (g.short hv hr hj ha hs h.form)

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Block
