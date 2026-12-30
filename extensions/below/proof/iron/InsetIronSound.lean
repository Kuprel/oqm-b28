import InsetIronChecked

/-!
# Soundness of the storage calculation

The actual transition and cost matrices can have nonrational entries.
Only small entrywise error bounds on those two matrices are used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron.Storage
open Matrix Minor Ends
noncomputable section

variable {s : Storage} {I : Type} [Fintype I] [DecidableEq I] {p : Frame I} {n : ℕ}
    {a : Basis I} {K : Matrix I I ℝ} {d : ℝ}

def tiny : ℝ := 1/2^148
def fine : ℝ := 1/2^220

def budget (n : ℕ) (d : ℝ) :=
  let m := (radius:ℝ)/scale
  let g := error n (d+0) d (m+m) m + residue
  error n d g m m + residue

structure Represents (s : Storage) (p : Frame I) (a : Basis I) (K : Matrix I I ℝ) (d : ℝ) : Prop where
  port : Near p p.extra (s.root p.n) scale a.ports.root d
  cost : Near p p (s.cost p.n) scale K d

theorem Checked.approx (h : s.Checked p.n) (hn : p.n ≤ 512) (g : s.Represents p a K d) :
    Near p.extra p.extra (s.result p.n) scale (test a.ports K (s.held p)) (budget p.n d) := by
  have hh := product_range (show p.n ≤ 4096 by omega)
  have hc := ((g.cost.sub h.precise).mul g.port).trim h.fe hh.1 h.advance
  have hp := (g.port.tmul hc).trim (h.fq.minus (twice_fit h.fd)) hh.2 h.join
  refine ⟨h.fq,scale_pos,?_⟩
  have ho := hp.close
  rw [sub_mat,twice_mat _ a] at ho
  unfold test pull
  rw [Matrix.mul_assoc]
  rw [sub_sub_eq_add_sub] at ho
  rw [add_assoc]
  have he : limit ((s.cost p.n).sub (s.store p.n)) scale =
      (radius:ℝ)/scale + (radius:ℝ)/scale := by
    simp only [limit,Board.sub,cost,store,slab,Board.raw,Nat.cast_add,add_div]
  rw [he] at ho
  exact ho

theorem budget_tiny (hn : n ≤ 512) : budget n tiny ≤ 1/2^64 := by
  have hn' : (n:ℝ) ≤ 512 := by exact_mod_cast hn
  have hh : budget n tiny ≤ budget 512 tiny := by
    unfold budget
    dsimp only [error,tiny,scale,radius,residue]
    gcongr
  exact hh.trans (by norm_num [budget,error,tiny,scale,radius,residue])

theorem budget_fine (hn : n ≤ 40) : budget n fine ≤ 1/2^155 := by
  have hn' : (n:ℝ) ≤ 40 := by exact_mod_cast hn
  have hh : budget n fine ≤ budget 40 fine := by
    unfold budget
    dsimp only [error,fine,scale,radius,residue]
    gcongr
  exact hh.trans (by norm_num [budget,error,fine,scale,radius,residue])

omit [DecidableEq I] in
theorem check_transpose (p : Ports I (Basis.Extra I)) (D : Matrix I I ℝ)
    (hk : Kᵀ = K) (hd : Dᵀ = D) :
    (test p K D)ᵀ = test p K D := by
  simp only [test,pull,transpose_add,transpose_mul,transpose_transpose,transpose_sub,
    hk,hd,Matrix.mul_assoc]

theorem Checked.sound (h : s.Checked p.n) (hn : p.n ≤ 512) (g : s.Represents p a K tiny)
    (hk : Kᵀ = K) : Safely (test a.ports K (s.held p)) :=
  h.final_safe hn (check_transpose _ _ hk h.sym)
    ((h.approx hn g).close.weaken (budget_tiny hn))

end
end Theory.KitaevCut.Inset.Machine.Iron.Storage
