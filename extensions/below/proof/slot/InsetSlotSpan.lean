import InsetSlotVerify

/-!
# Every visible triple lies in the supplied linear image

The 525 parameters are actual entries of the given triple. The proof
uses no rank assumption and no assumption about the result of the
external elimination.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
open Shell Ends.Line Matrix Finset
noncomputable section
variable {a b : Side} {p : Plan} {c : Center} {r : ℕ}

def project (p : Plan) (c : Center) (t : ℕ) := sample c (p.free (t%525))

theorem point_eval (p : Plan) (hc : permits a b c) (r : ℕ) :
    (combine (p.terms r) (p.point a b)).run 2964 (sample c) =
      (p.exact r).run 525 (p.project c) := by
  rw [exact,combine_eval,combine_eval]
  refine sum_congr rfl (fun k _ => ?_)
  rw [point,hc.coord_eq,Form.run_pos _ _ (by omega)]
  simp only [project,Nat.mod_mod]

theorem Checked.solve (h : p.Checked a b) (ha : 0 < a.unit) (hb : 0 < b.unit)
    (hc : permits a b c) (hr : r < 2964) :
    (p.den r:ℝ) * sample c r = (p.exact r).run 525 (p.project c) := by
  have hh := h.raw hr (sample c)
  rw [propose,explain,Form.run_mul,Form.run_add,Form.run_mul,hc.coord_eq,p.point_eval hc,
    combine_eval] at hh
  simp [hc.equation_zero h.left h.right ha hb] at hh
  have ht : 0 < (p.times r:ℝ) := by exact_mod_cast (h.ident hr).1.1
  apply mul_left_cancel₀ ht.ne'
  rwa [← _root_.mul_assoc,_root_.mul_comm (p.times r:ℝ)]

def cols (p : Plan) (k : ℕ) (t : Fin 525) : Matrix (Fin 26) (Fin 38) ℝ :=
  Matrix.of fun i j => p.coeff (pos k i j) t
def triples (p : Plan) (t : Fin 525) : Center :=
  ⟨p.cols 0 t,fun d => p.cols (if d then 2 else 1) t⟩
def params (p : Plan) (c : Center) (t : Fin 525) := p.project c t

theorem Checked.expand (h : p.Checked a b) (ha : 0 < a.unit) (hb : 0 < b.unit)
    (hc : permits a b c) (hr : r < 2964) :
    sample c r = ∑ t : Fin 525, p.params c t * p.coeff r t := by
  have hh := h.solve ha hb hc hr
  have hd : (p.den r:ℝ) ≠ 0 := by exact_mod_cast (h.positive hr).ne'
  rw [Form.run,← Fin.sum_univ_eq_sum_range] at hh
  simp only [coeff,params,← mul_div_assoc,← Finset.sum_div]
  rw [eq_div_iff hd,_root_.mul_comm,hh]
  exact sum_congr rfl (fun _ _ => _root_.mul_comm ..)

theorem Checked.get_eq (h : p.Checked a b) (ha : 0 < a.unit) (hb : 0 < b.unit)
    (hc : permits a b c) {k : ℕ} (hk : k < 3) :
    get c k = blend (p.params c) (p.cols k) := by
  ext i j
  have he := h.expand ha hb hc (pos_lt hk i.isLt j.isLt)
  rw [sample_pos _ hk i.isLt j.isLt] at he
  rw [blend_at]
  exact he

theorem Checked.span (h : p.Checked a b) (ha : 0 < a.unit) (hb : 0 < b.unit)
    (c : Center) (hc : c.Fit (a.basis 26) (b.basis 38)) :
    ∃ x, c = assemble x p.triples := by
  refine ⟨p.params c,?_⟩
  have hr : c.x = blend (p.params c) (p.cols 0) := h.get_eq ha hb hc (by decide : 0 < 3)
  have hz : c.z = fun d => blend (p.params c) (fun t => (p.triples t).z d) := by
    funext d
    cases d
    · exact h.get_eq ha hb hc (by decide : 1 < 3)
    · exact h.get_eq ha hb hc (by decide : 2 < 3)
  exact congrArg₂ Triple.mk hr hz

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
