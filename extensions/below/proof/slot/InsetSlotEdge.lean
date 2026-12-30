import InsetSlotTick

/-!
# Soundness of the individual equations

At an end the root satisfies a linear equation with its two children.
Multiplication by the common positive denominator clears all entries
of both transition matrices.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot
open Shell Ends.Line Matrix Finset
noncomputable section

variable {a b : Side} {n i j k : ℕ} {c : Center} {Z : ℕ → ℕ → Form}

theorem edge_ok (hv : a.vacuum < n) (hi : i < n)
    (hz : ∀ d < 3, ∀ k < n, (Z d k).valid 2964) : (edge a n i Z).valid 2964 := by
  exact (((hz 0 (by decide) i hi).minus ((hz 0 (by decide) _ hv).by_int _)).by_int _).minus
    ((Form.total_ok (fun k hk => (hz 1 (by decide) _ hk).by_int _)).plus
      (Form.total_ok (fun k hk => (hz 2 (by decide) _ hk).by_int _)))

theorem read_at {J : Type} (hv : a.vacuum < n) (X : Matrix (Fin n) J ℝ) (j : J) :
    ((a.basis n).read * X) () j = X ⟨a.vacuum,hv⟩ j := by
  rw [Matrix.mul_apply,sum_eq_single (⟨a.vacuum,hv⟩ : Fin n)]
  · simp [Side.basis]
  · intro k _ hk
    have h : k.val ≠ a.vacuum := fun he => hk (Fin.ext he)
    simp [Side.basis,h]
  · simp

theorem vac_at (hl : a.vacuum < 26) (hr : b.vacuum < 38) (h : permits a b c) :
    c.x ⟨a.vacuum,hl⟩ ⟨b.vacuum,hr⟩ = 0 := by
  have hh : (a.basis 26).read * c.x * (b.basis 38).readᵀ = 0 := h.vacant
  have hm : (b.basis 38).read * ((a.basis 26).read * c.x)ᵀ = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using
      congrArg Matrix.transpose hh
  have he := congrArg (fun M : Matrix Unit Unit ℝ => M () ()) hm
  simpa only [read_at hr,transpose_apply,read_at hl,Matrix.zero_apply] using he

theorem run_edge {J : Type} {x y z : Matrix (Fin n) J ℝ}
    (ha : 0 < a.unit) (hv : a.vacuum < n) (hi : i < n) (j : J) (w : ℕ → ℝ)
    (h0 : ∀ k : Fin n, (Z 0 k).run 2964 w = x k j)
    (h1 : ∀ k : Fin n, (Z 1 k).run 2964 w = y k j)
    (h2 : ∀ k : Fin n, (Z 2 k).run 2964 w = z k j)
    (h : (1-(a.basis n).initial*(a.basis n).read) * x =
      (a.basis n).trans false * y + (a.basis n).trans true * z) :
    (edge a n i Z).run 2964 w = 0 := by
  let t : Fin n := ⟨i,hi⟩
  let v : Fin n := ⟨a.vacuum,hv⟩
  have aux (d : Bool) (r : ℕ) (Y : Matrix (Fin n) J ℝ)
      (hy : ∀ k : Fin n, (Z r k).run 2964 w = Y k j) :
      (Form.total (fun k => Form.mul (a.trans d i k) (Z r k)) n).run 2964 w =
        (a.unit:ℝ) * ((a.basis n).trans d * Y) t j := by
    rw [Form.run_total,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    rw [Form.run_mul,hy]
    change _ = (a.unit:ℝ) * (((a.trans d i k:ℝ) / a.unit) * Y k j)
    have hh : (a.unit:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at h
  have he := congrArg (fun M : Matrix (Fin n) J ℝ => M t j) h
  simp only [Matrix.sub_apply,Matrix.add_apply] at he
  rw [Matrix.mul_apply,Fintype.sum_unique,show (default : Unit) = () from rfl,read_at hv] at he
  change x t j - (a.seed i:ℝ) * x v j = _ at he
  simp only [edge,Form.run_sub,Form.run_mul,Form.run_add,aux false 1 y h1,aux true 2 z h2]
  rw [h0 t,h0 v,Int.cast_natCast,he,_root_.mul_add,sub_self]

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot
