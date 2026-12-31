import ShadeBlocks

/-!
# Each type of move preserves positivity in both bases
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y : Vec n}

theorem Fourier.unmarked (hx : Fourier x) : Fourier (plain n *ᵥ x) := by
  induction n with
  | zero => rw [plain_zero,zero_mulVec];exact nil _
  | succ n ih =>
    obtain ⟨h,g⟩ := (split_iff _).mp hx
    rw [split_iff,(halves_plain _).1,(halves_plain _).2,
      add_add_add_comm,add_sub_add_comm,← mulVec_add,← mulVec_sub,← smul_add,← smul_sub]
    exact ⟨(ih h).add (hx.switch.1.scale (by norm_num)),
      (ih g).add (hx.switch.2.scale (by norm_num))⟩

theorem Fourier.stay (hx : Fourier x) : Fourier (idle n *ᵥ x) := by
  unfold idle
  rw [real_natural,add_mulVec,one_mulVec]
  exact hx.add hx.unmarked

theorem Fourier.mark (hx : Fourier x) : Fourier (paint n *ᵥ x) := by
  induction n with
  | zero => rw [paint_zero,zero_mulVec];exact nil _
  | succ n ih =>
    obtain ⟨h,g⟩ := (split_iff _).mp hx
    rw [split_iff,(halves_paint _).1,(halves_paint _).2]
    have h₁ := (ih h).add ((h.single.1.add g).scale (by norm_num : (0:ℝ) ≤ 2))
    have h₂ := (ih g).add ((g.single.2.add h).scale (by norm_num : (0:ℝ) ≤ 2))
    simp only [mulVec_add,mulVec_sub] at h₁ h₂
    constructor
    · convert h₁ using 1;module
    · convert h₂ using 1;module

def Cone (x : Vec n) := (∀ i, 0 ≤ x i) ∧ Fourier x

theorem primal (M : Count n) (hx : ∀ i, 0 ≤ x i) (i : Cube n) :
    0 ≤ (realOf M *ᵥ x) i :=
  sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx j)

theorem Cone.stay (hx : Cone x) : Cone (idle n *ᵥ x) :=
  ⟨primal _ hx.1,hx.2.stay⟩

theorem Cone.mark (hx : Cone x) : Cone (paint n *ᵥ x) :=
  ⟨primal _ hx.1,hx.2.mark⟩

theorem Cone.add (hx : Cone x) (hy : Cone y) : Cone (x+y) :=
  ⟨fun i => add_nonneg (hx.1 i) (hy.1 i),hx.2.add hy.2⟩

theorem free_cone (n : ℕ) : Cone (free n) := ⟨fun _ => zero_le_one,all _⟩
theorem zero_cone (n : ℕ) : Cone (0 : Vec n) := ⟨fun _ => le_rfl,nil _⟩

end
end Theory.KitaevCut.Shade
