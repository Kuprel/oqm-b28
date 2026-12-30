import ProductClosure

/-!
# Two small certificates valid at every depth
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

theorem finite_check {d : ℕ} [NeZero d] (r : Fin d → Vec n) (L R : Fin d → Fin d → ℤ)
    (hs : ∀ i, r 0 i = (Pi.single (vac n) 1 : Vec n) i)
    (hl : ∀ j i, 0 ≤ L j i)
    (hr : ∀ j i, 0 ≤ R j i)
    (al : ∀ j x, (left n *ᵥ r j) x = ∑ i, L j i * r i x)
    (ar : ∀ j x, (right n *ᵥ r j) x = ∑ i, R j i * r i x)
    (pr : ∀ i j, 0 ≤ r i ⬝ᵥ (gap n *ᵥ r j)) : Certificate r where
  start := by
    refine ⟨1,one_pos,Pi.single 0 1,?_,?_⟩
    · intro i
      simp [Pi.single_apply]
      split <;> norm_num
    · rw [one_smul,Finset.sum_eq_single 0]
      · rw [Pi.single_eq_same,one_smul]
        exact (funext hs).symm
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi,zero_smul]
      · simp
  closed := by
    intro b j
    cases b
    · refine ⟨1,one_pos,L j,hl j,?_⟩
      ext x
      simpa [move,Finset.sum_apply] using al j x
    · refine ⟨1,one_pos,R j,hr j,?_⟩
      ext x
      simpa [move,Finset.sum_apply] using ar j x
  pair := pr

def ray1 (i : Fin 2) : Vec 1 :=
  Sum.elim (fun _ => 1) (fun _ => ![(0:ℤ),1] i)

def ray2 (i : Fin 4) : Vec 2 :=
  Sum.elim
    (Sum.elim (fun _ => ![(1:ℤ),1,2,3] i) (fun _ => ![(0:ℤ),1,1,1] i))
    (Sum.elim (fun _ => ![(0:ℤ),0,0,1] i) (fun _ => ![(0:ℤ),0,1,1] i))

set_option maxRecDepth 5000

theorem certificate1 : Certificate ray1 := by
  apply finite_check ray1 ![![4,0],![0,4]] ![![6,2],![4,6]]
  all_goals decide +kernel

theorem certificate2 : Certificate ray2 := by
  apply finite_check ray2
    ![![8,0,0,0],![0,8,0,0],![0,4,0,4],![0,0,0,8]]
    ![![8,0,2,0],![0,8,0,2],![4,4,4,4],![0,4,0,12]]
  all_goals decide +kernel

end
end Theory.KitaevCut.Products
