import InsetLineMoments

/-!
# From the sum over pairs to the matrix quadratic form
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {n : ℕ} {u : Series}

def innerM (X Y : Matrix I J ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

def effect (D : Joint I J) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => ∑ k, ∑ l, D (i,j) (k,l) * X k l

def weigh (D : Joint I J) : ((I × J) → (I × J) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, ∑ y, D x y * f x y
  map_add' f g := by simp only [Pi.add_apply,_root_.mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => _root_.mul_left_comm _ _ _))

theorem collect_eq (T C : Joint I J) (f : PairIndex I J → ℝ) :
    collectPairs T C f = weigh T (fun x y => f (false,x,y)) +
      weigh C (fun x y => f (true,x,y)) := by
  rw [collectPairs,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [weigh,amount,LinearMap.coe_mk,AddHom.coe_mk,↓reduceIte,Bool.false_eq_true,
    Fintype.sum_prod_type]

def sw (D : Joint I J) : Joint J I := Matrix.of fun x y => D x.swap y.swap

theorem weigh_swap (D : Joint I J) (f : (J × I) → (J × I) → ℝ) :
    weigh D (fun x y => f x.swap y.swap) = weigh (sw D) f := by
  change ∑ x, ∑ y, D x y * f x.swap y.swap = ∑ x, ∑ y, D x.swap y.swap * f x y
  refine Fintype.sum_equiv (Equiv.prodComm I J) _ _ (fun x => ?_)
  exact Fintype.sum_equiv (Equiv.prodComm I J) _ _ (fun y => rfl)

omit [Fintype I] [Fintype J] in
theorem sw_tensors (Y : Matrix I I ℝ) (U : Matrix J J ℝ) :
    sw (tensors Y U) = tensors U Y := by
  ext
  exact _root_.mul_comm _ _

theorem effect_tensor (Y : Matrix I I ℝ) (U : Matrix J J ℝ) (X : Matrix I J ℝ) :
    effect (tensors Y U) X = Y * X * Uᵀ := by
  ext i j
  simp only [effect,of_apply,tensors,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem weigh_pair (D : Joint I J) (X Y : Matrix I J ℝ) :
    weigh D (fun x y => X y.1 y.2 * Y x.1 x.2) =
      innerM (effect D X) Y := by
  simp only [weigh,innerM,effect,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    of_apply,Finset.sum_mul,_root_.mul_assoc]

theorem inner_trace (X Y : Matrix I J ℝ) :
    innerM X Y = (Yᵀ * X).trace := by
  simp only [innerM,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => _root_.mul_comm _ _))

theorem inner_box (Y : Matrix I I ℝ) {U : Matrix J J ℝ} (h : Uᵀ = U)
    (A B : Matrix I K ℝ) (X : Matrix K J ℝ) :
    innerM (effect (tensors Y U) (B * X)) (A * X) = box (Aᵀ * Y * B) U X := by
  rw [effect_tensor,inner_trace,transpose_mul,box,h]
  simp only [Matrix.mul_assoc]

theorem weigh_use (D : Joint I J) (n : ℕ) (z : Bool)
    (f : (I × J) → (I × J) → Word → ℝ) :
    weigh D (fun i k => useAt n z (f i k)) =
      useAt n z (fun w => weigh D (fun i k => f i k w)) := by
  have e : (fun w => weigh D (fun i k => f i k w)) =
      ∑ i, ∑ k, D i k • f i k := by
    funext w
    simp only [weigh,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e]
  simp only [weigh,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul]

theorem weigh_segment (hu : Stops n u) (D : Joint I J) (z : Bool)
    (p q : I → Series) (b : J → Series) :
    weigh D (fun i k => segment z (p k.1) (b k.2) (q i.1) (b i.2) u u) =
      useAt n z (fun w => innerM (effect D (moment p b u w)) (moment q b u w)) := by
  simp only [seg hu]
  refine (weigh_use D n z (fun i k w =>
    middleOf (p k.1) (b k.2) u w * middleOf (q i.1) (b i.2) u w)).trans ?_
  apply congrArg (useAt n z)
  funext w
  exact weigh_pair D (moment p b u w) (moment q b u w)

theorem weigh_open (hu : Stops n u) (Y : Matrix I I ℝ) {U : Matrix J J ℝ} (hs : Uᵀ = U)
    (p : K → Series) (b : J → Series) (A B : Matrix I K ℝ) :
    weigh (tensors Y U) (fun i k =>
      segment false (push B p k.1) (b k.2) (push A p i.1) (b i.2) u u) =
      nodes n (fun w => box (Aᵀ * Y * B) U (moment p b u w)) := by
  rw [weigh_segment hu,use_open]
  simp only [left_push hu,inner_box Y hs]

end
end Theory.KitaevCut.Inset.Ends.Line
