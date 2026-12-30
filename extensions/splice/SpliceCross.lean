import SpliceProduct

/-!
# Interpolation at an interior junction

The endpoint square can be disconnected. A strictly positive eigenvector
there suffices to continue the sign argument to the endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

def slide (e : ℝ) (n : ℕ) (t : ℝ) : Mat (n+1+n) :=
  D e (n+1+n) + t • coupled n

theorem slide_tr (he : 0 < e) (n : ℕ) (t : ℝ) :
    (slide e n t)ᵀ = slide e n t := by
  rw [slide,transpose_add,(site he _).dsym,transpose_smul,coupled_tr he]

theorem slide_zero (e : ℝ) (n : ℕ) : slide e n 0 = D e (n+1+n) := by simp [slide]

theorem slide_one (e : ℝ) (n : ℕ) : slide e n 1 = split e n := by
  rw [slide,one_smul,join_eq]

theorem slide_square (he : 0 < e) (n : ℕ) (t : ℝ) :
    slide e n t * slide e n t =
      (1-t) • (D e (n+1+n) * D e (n+1+n)) +
      t • (split e n * split e n) - (t*(1-t)) • (1 : Mat (n+1+n)) := by
  simp only [slide,join_eq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,coupled_sq he]
  module

theorem slide_control (he : 0 < e) (ht : t ∈ Icc (0:ℝ) 1)
    {i j : Cube (n+1+n)} (hne : i ≠ j) :
    (slide e n t * slide e n t) i j ≤ (1-t) * (D e (n+1+n) * D e (n+1+n)) i j := by
  rw [slide_square he]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_ne hne,mul_zero,sub_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 (split_neg he _ _ _ hne))

theorem slide_connected (he : 0 < e) (n : ℕ) (ht : t ∈ Ico (0:ℝ) 1) :
    Neg (slide e n t * slide e n t) ∧ Conn (slide e n t * slide e n t) := by
  have st := site he (n+1+n)
  have a : 0 < 1-t := sub_pos.mpr ht.2
  have b := fun {i j : Cube (n+1+n)} (hne : i ≠ j) =>
    slide_control he ⟨ht.1,ht.2.le⟩ hne
  refine ⟨fun i j hne => (b hne).trans (mul_nonpos_of_nonneg_of_nonpos a.le (st.neg _ _ hne)),?_⟩
  intro S hS hc
  apply st.conn S hS
  intro i hi j hz
  by_cases h : i = j
  · exact h ▸ hi
  exact hc i hi j (lt_of_le_of_lt (b h) (mul_neg_of_pos_of_neg a
    ((st.neg _ _ h).lt_of_ne hz))).ne

theorem slide_good (he : 0 < e) (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ v r, Good (slide e n t) v r ∧ ∀ i, 0 < v i := by
  rcases ht.2.eq_or_lt with h | h
  · rw [h,slide_one]
    obtain ⟨_,s,hu⟩ := exists_arm he n
    obtain ⟨v,hv,hp⟩ := separated he hu
    exact ⟨v,_,hv,hp⟩
  obtain ⟨hn,hc⟩ := slide_connected he n ⟨ht.1,h⟩
  obtain ⟨v,r,hv⟩ := exists_good (slide_tr he n t) hn hc
  exact ⟨v,r,hv,hv.pos hn hc⟩

theorem slide_unique (he : 0 < e) (ht : t ∈ Icc (0:ℝ) 1)
    {u v : Cube (n+1+n) → ℝ} (hu : Good (slide e n t) u s)
    (hv : Good (slide e n t) v r) : s = r := by
  obtain ⟨w,z,hw,hp⟩ := slide_good he n ht
  have h1 := eig_unique (slide_tr he n t) hp hu.nonneg hu.ne hw.eig hu.eig
  have h2 := eig_unique (slide_tr he n t) hp hv.nonneg hv.ne hw.eig hv.eig
  exact h1.symm.trans h2

theorem crossing (he : 0 < e) (hn : NegativeAt e (n+1+n)) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u, Good (slide e n t) u 0 := by
  have ex (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ v r, Good (slide e n t) v r := by
    obtain ⟨v,r,hv,_⟩ := slide_good he n ht
    exact ⟨v,r,hv⟩
  have h1 : ∃ v r, Good (slide e n 1) v r ∧ 0 < r := by
    rw [slide_one]
    obtain ⟨_,s,hu⟩ := exists_arm he n
    obtain ⟨v,hv,_⟩ := separated he hu
    exact ⟨v,_,hv,mul_pos (by positivity) (he.trans_le (signed_lower he hu))⟩
  have h0 : ∃ u r, Good (slide e n 0) u r ∧ r < 0 := by rw [slide_zero];exact hn
  by_contra hno
  obtain ⟨v,z,hv,hz⟩ := h1
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : Cube (n+1+n) → ℝ) (r : ℝ)
      (hu : Good (slide e n t) u r) : r ≠ 0 := by
    rintro rfl
    rcases ht.1.eq_or_lt with a|a
    · subst t
      obtain ⟨p,q,hp,hq⟩ := h0
      exact hq.ne (slide_unique he ht hp hu)
    rcases ht.2.eq_or_lt with b|b
    · subst t
      exact hz.ne (slide_unique he ht hu hv)
    exact hno ⟨t,⟨a,b⟩,u,hu⟩
  have c : Continuous (slide e n) := by unfold slide;fun_prop
  obtain ⟨w,r,hw,hr⟩ := sign_path c ex (fun _ ht _ _ _ _ => slide_unique he ht) nz h0
  exact (hr.trans hz).ne (slide_unique he (by simp) hw hv)

end
end Theory.KitaevCut.Splice
