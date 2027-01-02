import ArmMapRational

/-! A finite family of two-endpoint comparisons covers a compact interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
theorem interpolate {Z W : Rect n m}
    (hl : Solid a x K Z W) (hr : Solid a y K Z W) (hb : b ∈ Icc x y) :
    Solid a b K Z W := by
  intro i j
  refine ⟨(hl i j).1,(hl i j).2.1,?_⟩
  have eq (z : ℝ) : (W * D z m) i j =
      (W * D b m) i j + (z-b) * (W * direction m) i j := by
    rw [affine z b,Matrix.mul_add,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rcases le_total 0 ((W * direction m) i j) with hp|hp
  · have h := (hl i j).2.2
    rw [eq x] at h
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.1) hp]
  · have h := (hr i j).2.2
    rw [eq y] at h
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2) hp]

structure Ticket (n : ℕ) where
  m : ℕ
  Z : Data n m
  W : Data n m
  l : ℚ
  r : ℚ

def interval (T : Ticket n) := Ioo (T.l:ℝ) T.r

def passes (a K : ℝ) (T : Ticket n) : Prop :=
  Solid a T.l K (embed T.Z) (embed T.W) ∧ Solid a T.r K (embed T.Z) (embed T.W)

def Covered (a x K : ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset (Ticket n), (∀ T ∈ S, passes a K T) ∧ Icc a x ⊆ ⋃ T ∈ S, interval T

theorem Covered.at_point (h : Covered a x K n) (hb : b ∈ Icc a x) :
    ∃ m, Upper a b K n m := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := mem_iUnion₂.mp (hs hb)
  exact ⟨T.m,(interpolate (hS T hT).1 (hS T hT).2 (Ioo_subset_Icc_self ht)).upper⟩

theorem make_cover (n : ℕ) (ha : 0 < a) (hx : x < 1)
    (h : ∀ b ∈ Icc a x, bulk b = 0 → bulk a = 0) : Covered a x 1 n := by
  classical
  let U := fun T : {T : Ticket n // passes a 1 T} => interval T.1
  have hu (T) : IsOpen (U T) := isOpen_Ioo
  have hc : Icc a x ⊆ ⋃ T, U T := by
    intro b hb
    obtain ⟨m,hm⟩ := (provide ha (ha.trans_le hb.1) (hb.2.trans_lt hx) (h b hb)).exists
    obtain ⟨_,_,hp⟩ := hm n
    obtain ⟨A,B,hq⟩ := rational hp
    obtain ⟨l,r,hi,hl,hr⟩ := segment hq
    exact mem_iUnion.mpr ⟨⟨⟨m,A,B,l,r⟩,hl,hr⟩,hi⟩
  obtain ⟨S,hs⟩ := isCompact_Icc.elim_finite_subcover U hu hc
  refine ⟨S.image Subtype.val,?_,?_⟩
  · intro T hT
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hT
    exact t.2
  · intro b hb
    obtain ⟨T,hT,ht⟩ := mem_iUnion₂.mp (hs hb)
    exact mem_iUnion₂.mpr ⟨T.1,Finset.mem_image_of_mem _ hT,ht⟩

end
end Theory.KitaevCut.ArmMap
