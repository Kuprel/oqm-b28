import Kitaev.Cut.Positive

/-!
# Positive eigenvectors for nonsymmetric real matrices

For a connected matrix with nonpositive off-diagonal entries we minimize
the upper comparison value on the probability simplex. A shift of the
matrix propagates a strict inequality to its neighbors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Theory.KitaevCut.Split
open Matrix Set
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ} {u v : ι → ℝ} {r s : ℝ}

/-- A positive right eigenvector specifies the comparison value. -/
structure Positive (A : Matrix ι ι ℝ) (u : ι → ℝ) (r : ℝ) : Prop where
  pos : ∀ i, 0 < u i
  eig : A *ᵥ u = r • u

private def simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private theorem compact_simplex : IsCompact (simplex ι) := by
  have id : simplex ι = Icc (fun _ => 0) (fun _ => 1) ∩ {x : ι → ℝ | ∑ i, x i = 1} := by
    ext x
    refine ⟨fun h => ⟨⟨h.1,fun i => ?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    show x i ≤ 1
    rw [← h.2]
    exact Finset.single_le_sum (f := x) (fun j _ => h.1 j) (Finset.mem_univ i)
  rw [id]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

/-- Componentwise comparison. -/
def Upper (A : Matrix ι ι ℝ) (r : ℝ) (u : ι → ℝ) : Prop :=
  ∀ i, (A *ᵥ u) i ≤ r * u i

private theorem normalize (h : Upper A r u) (hu : ∀ i, 0 < u i) [Nonempty ι] :
    ∃ w ∈ simplex ι, Upper A r w := by
  let c : ℝ := (∑ i, u i)⁻¹
  have p : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have pc : 0 < c := inv_pos.mpr p
  refine ⟨c • u, ⟨fun i => (mul_pos pc (hu i)).le, ?_⟩, fun i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ p.ne'
  · rw [mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (h i) pc.le

private theorem least_upper [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ r : ℝ, (∃ u ∈ simplex ι, Upper A r u) ∧
      ∀ t : ℝ, ∀ v : ι → ℝ, (∀ i, 0 < v i) → Upper A t v → r ≤ t := by
  let row := fun i => (A *ᵥ fun _ => 1) i
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ row Finset.univ_nonempty
  obtain ⟨z,hz,uz⟩ := normalize (A := A) (r := row j) (u := fun _ => 1)
    (fun i => by simpa using hj i (Finset.mem_univ _)) (fun _ => zero_lt_one)
  let total := fun v => ∑ i, (A *ᵥ v) i
  have bound (t : ℝ) (x : ι → ℝ) (hx : x ∈ simplex ι) (up : Upper A t x) : total x ≤ t := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => up i
    rwa [← Finset.mul_sum, hx.2, mul_one] at h
  obtain ⟨p,_,hp⟩ := compact_simplex.exists_isMinOn ⟨z,hz⟩
    (show Continuous total by unfold total mulVec dotProduct; fun_prop).continuousOn
  let S : Set (ℝ × (ι → ℝ)) := Icc (total p) (row j) ×ˢ simplex ι ∩ {q | Upper A q.1 q.2}
  have cmp : IsCompact S := by
    apply (isCompact_Icc.prod compact_simplex).inter_right
    simp only [Upper, ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le (by unfold mulVec dotProduct; fun_prop) (by fun_prop)
  have ne : S.Nonempty := ⟨(row j,z),⟨⟨(hp hz).trans (bound _ _ hz uz),le_rfl⟩,hz⟩,uz⟩
  obtain ⟨⟨r,x⟩,hx,hr⟩ := cmp.exists_isMinOn ne continuous_fst.continuousOn
  refine ⟨r,⟨x,hx.1.2,hx.2⟩,fun t v hv up => ?_⟩
  rcases le_total (row j) t with h|h
  · exact hx.1.1.2.trans h
  obtain ⟨w,hw,vw⟩ := normalize up hv
  exact hr (a := (t,w)) ⟨⟨⟨(hp hw).trans (bound _ _ hw vw),h⟩,hw⟩,vw⟩

private theorem propagate [Nonempty ι] (hc : Conn A)
    (U : Set (ι → ℝ)) (nn : ∀ x ∈ U, ∀ i, 0 ≤ x i)
    (ne : ∃ x ∈ U, x ≠ 0)
    (B : Matrix ι ι ℝ) (bn : ∀ i j, 0 ≤ B i j) (bp : ∀ i, 0 < B i i)
    (edges : ∀ i j, A i j ≠ 0 → 0 < B i j)
    (stable : ∀ x ∈ U, B *ᵥ x ∈ U) :
    ∃ x ∈ U, ∀ i, 0 < x i := by
  let F := fun x : ι → ℝ => {i | 0 < x i}
  obtain ⟨y,hy,ny⟩ := ne
  obtain ⟨S,⟨x,hx,eq⟩,hm⟩ :=
    (Set.toFinite (F '' U)).exists_maximal (show (F '' U).Nonempty from ⟨F y,y,hy,rfl⟩)
  have use (i j : ι) (b : 0 < B i j) (h : 0 < x j) : 0 < (B *ᵥ x) i := by
    apply Finset.sum_pos'
    · exact fun k _ => mul_nonneg (bn i k) (nn x hx k)
    · exact ⟨j,Finset.mem_univ j,mul_pos b h⟩
  have cl : ∀ i, 0 < (B *ᵥ x) i → 0 < x i := by
    have sub : S ⊆ F (B *ᵥ x) := by
      rw [← eq]
      exact fun i hi => use i i (bp i) hi
    have rev : F (B *ᵥ x) ⊆ S := hm ⟨_,stable x hx,rfl⟩ sub
    rw [← eq] at rev
    exact fun i h => rev h
  by_cases ns : {i | x i = 0}.Nonempty
  · have all : {i | x i = 0} = univ := by
      refine hc _ ns fun i hi j hij => ?_
      show x j = 0
      refine (nn x hx j).eq_or_lt.resolve_right ?_ |>.symm
      intro h
      exact (cl i (use i j (edges i j hij) h)).ne hi.symm
    have vac : F x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh : x i = 0 := (all ▸ mem_univ i : i ∈ {i | x i = 0})
      exact (show 0 < x i from hi).ne' hh
    have sub : F y ⊆ S := hm ⟨y,hy,rfl⟩ (by rw [← eq,vac]; exact empty_subset _)
    rw [← eq,vac] at sub
    exact (ny (funext fun i => ((nn y hy i).eq_or_lt.resolve_right
      (fun h => sub (show i ∈ F y from h))).symm)).elim
  · refine ⟨x,hx,fun i => lt_of_le_of_ne (nn x hx i) fun h => ns ⟨i,h.symm⟩⟩

/-- Perron comparison for a connected real matrix with nonpositive
off-diagonal entries, without a symmetry hypothesis. -/
theorem positive_exists [Nonempty ι] (hn : Neg A) (hc : Conn A) :
    ∃ u r, Positive A u r := by
  obtain ⟨r,⟨u,hu,up⟩,hr⟩ := least_upper A
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => A i i) Finset.univ_nonempty
  let d := A j j + 1
  let B : Matrix ι ι ℝ := d • 1 - A
  have bp (i) : 0 < B i i := by
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,mul_one,d]
    linarith [hj i (Finset.mem_univ _)]
  have bn (i k) : 0 ≤ B i k := by
    by_cases h : i = k
    · exact h ▸ (bp i).le
    simp [B,one_apply_ne h,hn i k h]
  have edges (i k) (h : A i k ≠ 0) : 0 < B i k := by
    by_cases hi : i = k
    · exact hi ▸ bp i
    simp [B,one_apply_ne hi,lt_of_le_of_ne (hn i k hi) h]
  let U := {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ Upper A r x}
  have nn : ∀ x ∈ U, ∀ i, 0 ≤ x i := fun _ h => h.1
  have un : u ≠ 0 := by
    rintro rfl
    simpa using hu.2
  let f := fun x => r • x - A *ᵥ x
  have fn (x) (hx : x ∈ U) (i) : 0 ≤ f x i := sub_nonneg.mpr (hx.2 i)
  have co (x) : B *ᵥ f x = f (B *ᵥ x) := by
    have com : B * A = A * B := by simp [B,sub_mul,mul_sub]
    simp only [f,mulVec_sub,mulVec_smul,mulVec_mulVec,com]
  have stable (x) (hx : x ∈ U) : B *ᵥ x ∈ U := by
    refine ⟨fun i => Finset.sum_nonneg fun k _ => mul_nonneg (bn i k) (hx.1 k),fun i => ?_⟩
    have h : 0 ≤ (B *ᵥ f x) i := Finset.sum_nonneg fun k _ => mul_nonneg (bn i k) (fn x hx k)
    rw [co] at h
    exact sub_nonneg.mp h
  obtain ⟨x,hx,px⟩ := propagate hc U nn ⟨u,⟨hu.1,up⟩,un⟩ B bn bp edges stable
  let V := {x : ι → ℝ | x ∈ U ∧ ∀ i, 0 < x i}
  have zu : f x = 0 := by
    by_contra nf
    have st : ∀ y ∈ f '' V, B *ᵥ y ∈ f '' V := by
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨_,⟨stable y hy.1,fun i => ?_⟩,(co _).symm⟩
      exact Finset.sum_pos' (fun k _ => mul_nonneg (bn i k) (hy.2 k).le)
        ⟨i,Finset.mem_univ _,mul_pos (bp i) (hy.2 i)⟩
    have nf' : ∀ y ∈ f '' V, ∀ i, 0 ≤ y i := by
      rintro _ ⟨y,hy,rfl⟩
      exact fn y hy.1
    obtain ⟨_,⟨y,hy,rfl⟩,py⟩ := propagate hc _ nf' ⟨_,⟨x,⟨hx,px⟩,rfl⟩,nf⟩ B bn bp edges st
    let t := fun i => (A *ᵥ y) i / y i
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    have lt : t k < r := (div_lt_iff₀ (hy.2 k)).mpr (sub_pos.mp (py k))
    exact lt.not_ge (hr _ _ hy.2 fun i => (div_le_iff₀ (hy.2 i)).mp (hk i (Finset.mem_univ _)))
  exact ⟨x,r,px,(sub_eq_zero.mp zu).symm⟩

/-- A positive eigenvector spans its eigenspace. -/
theorem Positive.span [Nonempty ι] (h : Positive A u r) (hn : Neg A)
    (hc : Conn A) (hv : A *ᵥ v = r • v) : ∃ t : ℝ, v = t • u := by
  let f := fun i => v i / u i
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let w := v - f j • u
  have wn (i) : 0 ≤ w i := sub_nonneg.mpr ((le_div_iff₀ (h.pos i)).mp (hj i (Finset.mem_univ _)))
  have jw : w j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (v j) (h.pos j).ne').symm
  have ew : A *ᵥ w = r • w := by
    rw [show w = v - f j • u from rfl,mulVec_sub,hv,mulVec_smul,h.eig,smul_sub,smul_comm (f j)]
  refine ⟨f j,sub_eq_zero.mp (show w = 0 from ?_)⟩
  exact by_contra fun nw => (pos_of_nonneg hn hc wn nw ew j).ne' jw

/-- A real square eigenvalue on the positive cone comes from the
unsquared matrix. -/
theorem positive_of_square [Nonempty ι] (hn : Neg (A*A)) (hc : Conn (A*A)) :
    ∃ u r, Positive A u r := by
  obtain ⟨u,r,h⟩ := positive_exists hn hc
  have hv : (A*A) *ᵥ (A *ᵥ u) = r • (A *ᵥ u) := by
    rw [mulVec_mulVec,Matrix.mul_assoc,← mulVec_mulVec,h.eig,mulVec_smul]
  obtain ⟨t,ht⟩ := h.span hn hc hv
  exact ⟨u,t,h.pos,ht⟩

theorem Positive.square (h : Positive A u r) : Positive (A*A) u (r^2) := by
  refine ⟨h.pos,?_⟩
  rw [← mulVec_mulVec,h.eig,mulVec_smul,h.eig,smul_smul,pow_two]

theorem overlap [Nonempty ι] (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < v ⬝ᵥ u :=
  Finset.sum_pos (fun i _ => mul_pos (hv i) (hu i)) Finset.univ_nonempty

theorem Positive.left (h : Positive Aᵀ v s) (w : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = s * (v ⬝ᵥ w) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h.eig,smul_dotProduct,smul_eq_mul]

theorem Positive.same [Nonempty ι] (h : Positive A u r) (h' : Positive Aᵀ v s) : r = s := by
  have c := h'.left u
  rw [h.eig,dotProduct_smul,smul_eq_mul] at c
  exact mul_right_cancel₀ (overlap h.pos h'.pos).ne' c

theorem Positive.comparison [Nonempty ι] (h : Positive Aᵀ v s)
    (hu : ∀ i, 0 < u i) (up : Upper A r u) : s ≤ r := by
  apply le_of_mul_le_mul_right _ (overlap hu h.pos)
  rw [← h.left]
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (up i) (h.pos i).le

end
end Theory.KitaevCut.Split
