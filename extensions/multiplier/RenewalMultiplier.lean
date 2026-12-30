import RenewalEndDecay

/-!
# The multiplier and its finite-rank term

A middle gate is either unrestricted or supported on the empty word.
In the second case the end symbols constitute a finite-rank operator.
Project away the empty coordinate before and after both terms.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : ℝ}

theorem margin_empty : Margin 1 empty := by
  have hh : Short 0 empty := by
    intro w hw
    cases w with
    | nil => simp [depth] at hw
    | cons => rfl
  exact ⟨2,by norm_num,hh.weighted _⟩

theorem metric_decay (hr : 0 < r) (q : J → Series) (hq : ∀ i, Margin 1 (q i))
    (H : Matrix J J ℝ) : (metric r q H).Decay r := by
  apply decay_list
  intro i
  exact part_decay hr margin_empty (hq i.2) margin_empty (hq i.1)

def leftPart (p : I → Series) (Y : Matrix I I ℝ) (k : I × I) : Part :=
  ⟨Y k.2 k.1,openGate,p k.2,empty,p k.1,empty⟩

def leftOp (r : ℝ) (p : I → Series) (Y : Matrix I I ℝ) :=
  operator r openGate (leftPart p Y)

theorem left_decay (hr : 0 < r) (p : I → Series) (hp : ∀ i, Margin 1 (p i))
    (Y : Matrix I I ℝ) : (leftOp r p Y).Decay r := by
  apply decay_list
  intro i
  exact part_decay hr (hp i.2) margin_empty (hp i.1) margin_empty

abbrev PairIndex (I J : Type) := Bool × (I × J) × (I × J)
abbrev Joint (I J : Type) := Matrix (I × J) (I × J) ℝ

def tensors (Y : Matrix I I ℝ) (U : Matrix J J ℝ) : Joint I J :=
  Matrix.of fun a b => Y a.1 b.1 * U a.2 b.2

def jointPart (p : I → Series) (q : J → Series) (T C : Joint I J)
    (k : PairIndex I J) : Part :=
  let x := k.2.1
  let y := k.2.2
  ⟨if k.1 then C x y else T x y,if k.1 then closedGate else openGate,
    p y.1,q y.2,p x.1,q x.2⟩

def multiplier (r : ℝ) (p : I → Series) (q : J → Series) (T C : Joint I J) :=
  operator r cutGate (jointPart p q T C)

theorem mult_decay (hr : 0 < r) {p : I → Series} {q : J → Series}
    (hp : ∀ i, Margin 1 (p i)) (hq : ∀ j, Margin 1 (q j)) (T C : Joint I J) :
    (multiplier r p q T C).Decay r := by
  apply decay_list
  intro k
  exact part_decay hr (hp k.2.2.1) (hq k.2.2.2) (hp k.2.1.1) (hq k.2.1.2)

omit [Fintype I] [Fintype J] in
theorem tensors_sym {Y : Matrix I I ℝ} {U : Matrix J J ℝ} (hy : Yᵀ = Y) (hu : Uᵀ = U) :
    (tensors Y U)ᵀ = tensors Y U := by
  ext i j
  exact congrArg₂ (· * ·) (congrArg (fun H : Matrix I I ℝ => H i.1 j.1) hy)
    (congrArg (fun H : Matrix J J ℝ => H i.2 j.2) hu)

theorem mult_sym (hr : r ≠ 0) (p : I → Series) (q : J → Series) {T C : Joint I J}
    (ht : Tᵀ = T) (hc : Cᵀ = C) : Transfer.Symmetric r (multiplier r p q T C).act := by
  apply symmetric_list hr (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm (I × J) (I × J)))
  rintro ⟨e,x,y⟩
  have h₁ : C y x = C x y := congrArg (fun H : Joint I J => H x y) hc
  have h₂ : T y x = T x y := congrArg (fun H : Joint I J => H x y) ht
  simp [jointPart,Part.swap,h₁,h₂]

def switch (σ : I → ℝ) (τ : J → ℝ) (T : Joint I J) :=
  ∀ x y, T x y ≠ 0 → σ y.1 * τ y.2 * σ x.1 * τ x.2 = -1

theorem mult_flip (hr : r ≠ 0) {p : I → Series} {q : J → Series} {T C : Joint I J}
    {σ : I → ℝ} {τ : J → ℝ} (hp : ∀ i, Pure (σ i) (p i)) (hq : ∀ j, Pure (τ j) (q j))
    (ht : switch σ τ T) (hc : switch σ τ C) : Exchanges (multiplier r p q T C).act := by
  apply exchanges_list hr
  rintro ⟨e,x,y⟩
  by_cases hh : (jointPart p q T C (e,x,y)).coeff = 0
  · exact Or.inl hh
  · refine Or.inr ⟨_,_,_,_,hp y.1,hq y.2,hp x.1,hq x.2,?_⟩
    cases e
    · exact ht x y hh
    · exact hc x y hh

end
end Theory.KitaevCut.Renewal.Ends
