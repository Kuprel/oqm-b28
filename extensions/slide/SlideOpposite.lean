import SlideMixed

/-!
# The two overlaps at opposite insertion positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem has_positive (b : Bool) (hi : i ≤ n) {x : Vec n} (hx : ∀ k, 0 < x k) :
    ∃ j, 0 < slot b i x j := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    cases b
    · exact ⟨Sum.inl (vac 0),hx _⟩
    · exact ⟨Sum.inr (vac 0),hx _⟩
  | succ n ih =>
    cases i with
    | zero =>
      cases b
      · exact ⟨Sum.inl (vac (n+1)),hx _⟩
      · exact ⟨Sum.inr (vac (n+1)),hx _⟩
    | succ i =>
      obtain ⟨j,hj⟩ := ih (Nat.le_of_succ_le_succ hi) (x := kept x) (fun k => hx (Sum.inl k))
      exact ⟨Sum.inl j,hj⟩

variable {u : Vec n} {v : Vec (n+1)}

theorem overlap_pos (b : Bool) (hi : i ≤ n) (hr : 0 < r)
    {x : Vec n} (hx : ∀ k, 0 < x k) (hv : Good (D r (n+1)) v a) :
    0 < slot b i x ⬝ᵥ v := by
  obtain ⟨j,hj⟩ := has_positive b hi hx
  exact Finset.sum_pos' (fun z _ => mul_nonneg
    (slot_nonneg b hi (fun k => (hx k).le) z) (hv.nonneg z))
    ⟨j,mem_univ _,mul_pos hj (hv.pos (site hr _).neg (site hr _).conn j)⟩

theorem base_pos (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    0 < baseAt i u v :=
  overlap_pos false hi hr (hu.pos (site ht _).neg (site ht _).conn) hv

theorem step_pos (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    0 < stepAt i u v :=
  overlap_pos true hi hr (x := shift i u) (fun _ => hu.pos (site ht _).neg (site ht _).conn _) hv

theorem opposite (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    Real.sqrt 2 * baseAt i u v = baseAt (n-i) u v + stepAt (n-i) u v := by
  obtain ⟨c,hc,uc,ec⟩ := invariant ht hu
  obtain ⟨d,hd,vd,ed⟩ := invariant hr hv
  have he : Real.sqrt 2 * c = d := by
    refine (sq_eq_sq₀ (by positivity) hd.le).mp ?_
    rw [mul_pow,Real.sq_sqrt (by norm_num),pow_two,ec,pow_two,ed,pow_succ,mul_comm]
  have eq := walsh_dot (slot false i u) v
  rw [walsh_slot hi,uc,vd,copy_scale,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,copyAt,add_dotProduct,← ed] at eq
  apply (mul_left_cancel₀ (mul_pos hc hd).ne')
  unfold baseAt stepAt
  rw [← mul_assoc,show c*d*Real.sqrt 2=d*d by rw [mul_right_comm,mul_comm c,he]]
  linarith only [eq]

theorem opposite_rev (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    Real.sqrt 2 * baseAt (n-i) u v = baseAt i u v + stepAt i u v := by
  simpa only [Nat.sub_sub_self hi] using opposite (Nat.sub_le n i) ht hr hu hv

end
end Theory.KitaevCut.Slide
