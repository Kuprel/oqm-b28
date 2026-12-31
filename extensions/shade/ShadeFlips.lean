import ShadeCone

/-!
# Toggling either of the first two masks preserves both comparison inequalities
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y : Vec n}

theorem sum_kept (x y : Vec (n+1)) : kept (x+y) = kept x + kept y := rfl
theorem sum_added (x y : Vec (n+1)) : added (x+y) = added x + added y := rfl
theorem diff_kept (x y : Vec (n+1)) : kept (x-y) = kept x - kept y := rfl
theorem diff_added (x y : Vec (n+1)) : added (x-y) = added x - added y := rfl

theorem halves_T (x : Vec (n+1)) :
    kept (T (n+1) *ᵥ x) = added x ∧ added (T (n+1) *ᵥ x) = kept x :=
  ⟨funext (T_inl n x),funext (T_inr n x)⟩

theorem halves_J (x : Vec (n+1)) :
    kept (J (n+1) *ᵥ x) = T n *ᵥ added x ∧ added (J (n+1) *ᵥ x) = T n *ᵥ kept x := by
  constructor
  · funext i
    refine (congrFun (fromBlocks_mulVec 0 (T n) (T n) 0 x) (Sum.inl i)).trans ?_
    simp only [Sum.elim_inl,zero_mulVec,zero_add];rfl
  · funext i
    refine (congrFun (fromBlocks_mulVec 0 (T n) (T n) 0 x) (Sum.inr i)).trans ?_
    simp only [Sum.elim_inr,zero_mulVec,add_zero];rfl

theorem Fourier.single (hx : Fourier x) :
    Fourier (x + T n *ᵥ x) ∧ Fourier (x - T n *ᵥ x) := by
  cases n with
  | zero =>
    rw [T,one_mulVec,sub_self]
    exact ⟨hx.add hx,nil _⟩
  | succ n =>
    obtain ⟨h,g⟩ := (split_iff _).mp hx
    rw [split_iff,split_iff (x - _),sum_added,sum_kept,diff_added,diff_kept,
      (halves_T _).1,(halves_T _).2,add_comm (added x) (kept x),sub_self,
      ← neg_sub (kept x) (added x),add_neg_cancel,sub_neg_eq_add]
    exact ⟨⟨h.add h,nil _⟩,nil _,g.add g⟩

theorem Fourier.double (hx : Fourier x) :
    Fourier (x + J n *ᵥ x) ∧ Fourier (x - J n *ᵥ x) := by
  cases n with
  | zero =>
    rw [J,one_mulVec,sub_self]
    exact ⟨hx.add hx,nil _⟩
  | succ n =>
    obtain ⟨h,g⟩ := (split_iff _).mp hx
    rw [split_iff,split_iff (x - _),sum_added,sum_kept,diff_added,diff_kept,
      (halves_J _).1,(halves_J _).2]
    have ha := h.single
    have hb := g.single
    simp only [mulVec_add,mulVec_sub] at ha hb
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · convert ha.1 using 1;module
    · convert hb.2 using 1;module
    · convert ha.2 using 1;module
    · convert hb.1 using 1;module

theorem Fourier.compare (hx : Fourier x) (hy : Fourier y) :
    x ⬝ᵥ (J n *ᵥ y) ≤ x ⬝ᵥ y := by
  have h := hx.dot hy.double.2
  rwa [dotProduct_sub,sub_nonneg] at h

theorem Fourier.switch {u : Vec (n+1)} (hu : Fourier u) :
    Fourier (kept u + J n *ᵥ added u) ∧ Fourier (kept u - J n *ᵥ added u) := by
  obtain ⟨h,g⟩ := (split_iff _).mp hu
  have ha := h.double
  have hb := g.double
  simp only [mulVec_add,mulVec_sub] at ha hb
  constructor
  · apply Fourier.halve
    convert ha.1.add hb.2 using 1;module
  · apply Fourier.halve
    convert ha.2.add hb.1 using 1;module

end
end Theory.KitaevCut.Shade
