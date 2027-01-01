import ConeWeightsTranslate

/-!
# Grouping odd configurations related by cyclic shifts
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeWeights
open InverseCone KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} {label : Bits (n+3) → ι}

def Covers (label : Bits (n+3) → ι) : Prop :=
  ∃ rep : ι → Bits (n+3), ∀ x, negative x → ∃ i : ℤ,
    ∀ j, rep (label x) j = x ((i : Fin (n+3))+j)

def lift (label : Bits (n+3) → ι) (v : ι → ℝ) : Vec n :=
  fun x => if negative x then ↑(gauge x * v (label x)) else 0

theorem lift_add (label : Bits (n+3) → ι) (u v : ι → ℝ) :
    lift label (u+v) = lift label u + lift label v := by
  funext x
  by_cases h : negative x
  · simp only [lift,ite_eq_left h,Pi.add_apply,mul_add,Complex.ofReal_add]
  simp [lift,h]

theorem lift_scale (label : Bits (n+3) → ι) (t : ℝ) (u : ι → ℝ) :
    lift label (t • u) = (t:ℂ) • lift label u := by
  funext x
  by_cases h : negative x
  · simp [lift,mul_left_comm]
  simp [lift,h]

theorem lifted_ground (hc : Covers label) (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ 0 < nsq (lift label v) ∧
      nsq (charge (n+3) α *ᵥ lift label v) = 2 * ringE α n * nsq (lift label v) := by
  obtain ⟨rep,hr⟩ := hc
  let i : Bits (n+3) := flip 0 (fun _ => 1)
  have hi : negative i := by rw [negative,show i = flip 0 (fun _ => 1) from rfl,
    parity_flip,parity_vacuum]
  obtain ⟨u,hu,hui⟩ := exists_at (by omega) ha (ring_ground α n) hi
  have hp : 0 < nsq u := size_pos (fun h => hui (congrFun h i))
  let v : ι → ℝ := fun j => ‖u (rep j)‖
  have he : lift label v = SignRule.modulus negative gauge u := by
    funext x
    by_cases hx : negative x
    · obtain ⟨k,hk⟩ := hr x hx
      have hw := ground_shift (by omega) ha (ring_ground α n) hu hp (i := k)
        (x := x) (y := rep (label x)) hk
      simp [lift,SignRule.modulus,v,hw]
    simp [lift,SignRule.modulus,hx]
  have hm : lift label v ∈ eigenspace (n+3) α (ringE α n) := by
    rw [he]
    exact mem_iff.mpr ((ringRule (Ioo_subset_Ioc_self ha) (by omega) _).modulus_kernel
      (ring_ground α n).1 (mem_iff.mp hu))
  refine ⟨v,fun _ => norm_nonneg _,size_pos ?_,?_⟩
  · rw [he]
    intro hz
    have e := congrFun hz i
    simp only [SignRule.modulus,ite_eq_left hi,Pi.zero_apply,Complex.ofReal_eq_zero,
      mul_eq_zero,norm_eq_zero] at e
    rcases e with f|f
    · have := gauge_sq i
      rw [f] at this
      norm_num at this
    exact hui f
  have e := congrArg (fun z => star (lift label v) ⬝ᵥ z) (charge_square hm)
  rw [mulVec_mulVec,nsq_mulVec (charge_herm (by omega) _),dotProduct_smul,
    nsq_star,smul_eq_mul] at e
  exact_mod_cast e

variable [Fintype ι] [DecidableEq ι]

def mass (label : Bits (n+3) → ι) (i : ι) : ℝ :=
  (((Finset.univ.filter negative).filter fun x => label x = i).card : ℝ)

theorem lift_pair (label : Bits (n+3) → ι) (u v : ι → ℝ) :
    (star (lift label u) ⬝ᵥ lift label v).re = ∑ i, mass label i * u i * v i := by
  have e := Finset.sum_fiberwise_of_maps_to' (s := Finset.univ.filter negative)
    (t := Finset.univ) (g := label) (fun x _ => Finset.mem_univ (label x)) (fun i => u i * v i)
  have f : (∑ i, mass label i * u i * v i) =
      ∑ x ∈ Finset.univ.filter negative, u (label x) * v (label x) := by
    simpa only [mass,Finset.sum_const,nsmul_eq_mul,mul_assoc] using e
  rw [f,Finset.sum_filter,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : negative x
  · simp only [Pi.star_apply,lift,ite_eq_left h,Complex.star_def,Complex.conj_ofReal,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    linear_combination u (label x) * v (label x) * gauge_sq x
  simp [lift,h]

end
end Theory.KitaevPauli.Ring.ConeWeights
