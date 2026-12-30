import RenewalLengths

/-!
# Separating two words by a one

At a nonzero split of an even first factor, the left word has positive
sign. Two such splits necessarily have another one between them.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset
noncomputable section

namespace Separator

abbrev Pair := Word × Word

def prependBit (i : Bool) (p : Pair) : Pair := (i :: p.1, p.2)

theorem prependBit_injective (i : Bool) : Function.Injective (prependBit i) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [prependBit] using h

def cuts : Word → Finset Pair
  | [] => ∅
  | false :: w => (cuts w).image (prependBit false)
  | true :: w => insert ([],w) ((cuts w).image (prependBit true))

def join (p : Pair) : Word := p.1 ++ true :: p.2

@[simp] theorem mem_cuts {p : Pair} {w : Word} : p ∈ cuts w ↔ join p = w := by
  rcases p with ⟨a,b⟩
  induction w generalizing a b with
  | nil => simp [cuts, join]
  | cons i w ih =>
    cases i <;> cases a <;> simp [cuts, join, prependBit, ih, Finset.mem_image] <;> exact and_comm

theorem concat (f g : Series) (w : Word) :
    (f ⋆ᵣ y ⋆ᵣ g) w = ∑ p ∈ cuts w, f p.1 * g p.2 := by
  induction w generalizing f with
  | nil => simp [cuts, y]
  | cons i w ih =>
    cases i
    · rw [cuts, sum_image (prependBit_injective _).injOn, mul, ih]
      simp [y_mul, put, prependBit, tailAt]
    · have hn : ([],w) ∉ (cuts w).image (prependBit true) := by simp [prependBit]
      rw [cuts, sum_insert hn, sum_image (prependBit_injective _).injOn, mul, ih]
      simp [prependBit, y_mul, put, tailAt]

noncomputable def eligible (w : Word) : Finset Pair := (cuts w).filter (fun p => sign p.1 = 1)

@[simp] theorem mem_eligible {p : Pair} {w : Word} :
    p ∈ eligible w ↔ join p = w ∧ sign p.1 = 1 := by
  simp [eligible]

theorem even_concat {f : Series} (hf : grade f = f) (g : Series) (w : Word) :
    (f ⋆ᵣ y ⋆ᵣ g) w = ∑ p ∈ eligible w, f p.1 * g p.2 := by
  classical
  rw [concat, eligible, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : sign p.1 = 1
  · simp [hp]
  · have h : sign p.1 * f p.1 = f p.1 := congrFun hf _
    have hz : f p.1 = 0 := by
      by_contra ha
      exact hp (mul_right_cancel₀ ha (by simpa using h : sign p.1 * f p.1 = 1 * f p.1))
    simp [hp, hz]

theorem reverse_concat (f g : Series) :
    reflected (f ⋆ᵣ y ⋆ᵣ g) = reflected g ⋆ᵣ y ⋆ᵣ reflected f := by
  funext w
  rw [reflected, concat, concat]
  let flip : Pair → Pair := fun p => (p.2.reverse, p.1.reverse)
  have hi (p : Pair) : flip (flip p) = p := by simp [flip]
  have hj (p : Pair) : join (flip p) = (join p).reverse := by simp [flip, join]
  apply sum_bij (fun p _ => flip p)
  · intro p hp
    rw [mem_cuts, hj, mem_cuts.mp hp, List.reverse_reverse]
  · intro p _ q _ he
    simpa only [hi] using congrArg flip he
  · intro p hp
    exact ⟨flip p, mem_cuts.mpr (by rw [hj, mem_cuts.mp hp]), hi p⟩
  · intro p _
    simp [flip, reflected, mul_comm]

def initial : Word → ℕ
  | [] => 0
  | false :: w => initial w + 1
  | true :: _ => 0

theorem initial_le (w : Word) : initial w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => cases i <;> simp [initial, ih]

theorem initial_lt (a b : Word) (ha : sign a = -1) :
    initial (a ++ true :: b) < a.length := by
  induction a with
  | nil => norm_num [sign] at ha
  | cons i a ih =>
    cases i
    · simpa [initial] using ih ha
    · simp [initial]

theorem gap {p q : Pair} {w : Word} (hp : p ∈ eligible w) (hq : q ∈ eligible w)
    (hlt : p.1.length < q.1.length) :
    p.1.length + initial p.2 + 1 < q.1.length := by
  obtain ⟨hp,sp⟩ := mem_eligible.mp hp
  obtain ⟨hq,sq⟩ := mem_eligible.mp hq
  have he := hp.trans hq.symm
  unfold join at he
  rcases List.append_eq_append_iff.mp he with ⟨a,h1,h2⟩ | ⟨b,h1,_⟩
  · cases a with
    | nil => simp [h1] at hlt
    | cons i a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      have hi := h2.1.symm
      subst i
      rw [h1, sign_append, sp, sign] at sq
      have ht := initial_lt a q.2 (by linarith)
      rw [h2.2, h1, List.length_append, List.length_cons]
      omega
  · rw [h1, List.length_append] at hlt
    omega

end Separator
end
end Theory.KitaevCut.Renewal
