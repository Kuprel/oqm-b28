import KinkWindowProject

/-!
# Four nonnegative vectors for every window
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkWindow
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}

def rem (t : ℝ) (v w : V n) := -(D t n *ᵥ v + w)

def pass (t : ℝ) (v w : V (n+1)) := lo w + t • hi v

structure Window (t : ℝ) (v w : V n) : Prop where
  pos : ∀ z, 0 < v z
  left : ∀ z, 0 ≤ w z
  dual : ∀ z, 0 ≤ walsh n v z
  right : ∀ z, 0 ≤ walsh n (rem t v w) z

theorem root_window (ht : 0 < t) (hu : Good (D t n) u 0) :
    Window t u 0 ∧ rem t u 0 = 0 := by
  have e : rem t u 0 = 0 := by rw [rem,kernel hu,add_zero,neg_zero]
  have g : ∀ z, 0 < u z := hu.pos (site ht n).neg (site ht n).conn
  refine ⟨⟨g,fun _ => le_rfl,?_,?_⟩,e⟩
  · rw [fixed ht hu]
    exact fun z => (g z).le
  · rw [e]
    have h := wscale 0 (0 : V n)
    simp only [zero_smul] at h
    rw [h]
    exact fun _ => le_rfl

theorem left_rem (x y : V (n+1)) :
    rem t (lo x) (pass t x y) = lo (rem t x y) := by
  have h : lo (rem t x y) = -(lo (D t (n+1) *ᵥ x) + lo y) := rfl
  rw [h,Dlo,rem,pass,add_assoc,add_comm (t • hi x)]

theorem dual_rem (x y : V n) : walsh n (rem t x y) = rem t (walsh n x) (walsh n y) := by
  rw [rem,wneg,wadd,wD,rem]

theorem last_rem (x y : V (n+1)) :
    (2*f) • walsh n (rem t (avg n x) (avg n y)) =
      lo (walsh (n+1) (rem t x y)) + t • hi (walsh (n+1) x) := by
  rw [dual_rem,dual_rem,← left_rem,rem,rem,pass,lo_walsh,lo_walsh,smul_neg,smul_add,
    ← mulVec_smul]
  abel

variable {x y : V (n+1)}

theorem Window.drop (h : Window t x y) (ht : 0 < t) :
    Window t (lo x) (pass t x y) := by
  refine ⟨fun z => h.pos _,?_,positive_lo _ h.dual,?_⟩
  · exact fun z => add_nonneg (h.left _) (mul_nonneg ht.le (h.pos _).le)
  · rw [left_rem]
    exact positive_lo _ h.right

theorem avg_pos (x : V (n+1)) (h : ∀ z, 0 < x z) (z : Cube n) : 0 < avg n x z := by
  induction n with
  | zero => exact div_pos (add_pos (h _) (h _)) (by norm_num : (0:ℝ) < 2)
  | succ n ih =>
    cases z with
    | inl i => exact ih (lo x) (fun z => h _) i
    | inr i => exact ih (hi x) (fun z => h _) i

theorem Window.fold (h : Window t x y) (ht : 0 < t) :
    Window t (avg n x) (avg n y) := by
  refine ⟨avg_pos x h.pos,avg_mono _ h.left,positive_avg _ h.dual,?_⟩
  intro z
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) f_pos)
  change 0 ≤ ((2*f) • walsh n (rem t (avg n x) (avg n y))) z
  rw [last_rem]
  exact add_nonneg (h.right _) (mul_nonneg ht.le (h.dual _))

end
end Theory.KitaevCut.KinkWindow
