import InsetCriteria

/-!
# Disjoint intervals for the two zero runs

The interval at a valid cut starts before the last zeros of its
prefix and stops just after the first zeros of its suffix.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

def left (p : Pair) := initial p.1.reverse
def right (p : Pair) := initial p.2
def width (p : Pair) := left p + right p
def beginAt (p : Pair) := p.1.length - left p

theorem left_le (p : Pair) : left p ≤ p.1.length := by
  simpa only [left,List.length_reverse] using initial_le p.1.reverse

theorem right_le (p : Pair) : right p ≤ p.2.length := initial_le _

theorem initial_neg (u : Word) (h : sign u = -1) (v w : Word) :
    initial (u ++ v) = initial (u ++ w) := by
  induction u with
  | nil => norm_num [sign] at h
  | cons i u ih =>
    cases i
    · simp only [List.cons_append,initial,ih h]
    · rfl

theorem apart (u : Word) (h : sign u = -1) (v w : Word) :
    initial (u ++ true :: v) + initial (u.reverse ++ true :: w) < u.length := by
  induction u generalizing v w with
  | nil => norm_num [sign] at h
  | cons c u ih =>
    cases c
    · have hz := ih h v (false :: w)
      simp only [List.cons_append,initial,List.reverse_cons,List.append_assoc,
        List.nil_append,List.length_cons]
      rw [initial_neg u.reverse (by rw [sign_reverse];exact h) _ (true :: false :: w)]
      omega
    · have hz := initial_lt (u.reverse ++ [true]) w (by simpa [sign_reverse] using
        (show sign (true :: u).reverse = -1 by rwa [sign_reverse]))
      simpa only [List.cons_append,initial,List.reverse_cons,List.length_append,
        List.length_reverse,List.length_cons,List.length_nil,zero_add] using hz

variable {p q : Pair} {w : Word}

theorem space (hp : p ∈ eligible w) (hq : q ∈ eligible w)
    (hlt : p.1.length < q.1.length) :
    p.1.length + right p + 1 < beginAt q := by
  obtain ⟨hp,sp⟩ := mem_eligible.mp hp
  obtain ⟨hq,sq⟩ := mem_eligible.mp hq
  have he := hp.trans hq.symm
  unfold join at he
  rcases List.append_eq_append_iff.mp he with ⟨a,h1,h2⟩ | ⟨b,h1,_⟩
  · cases a with
    | nil => simp [h1] at hlt
    | cons i a =>
      simp only [List.cons_append,List.cons.injEq] at h2
      have hi := h2.1.symm
      subst i
      rw [h1,sign_append,sp,sign] at sq
      have ht := apart a (by linarith) q.2 p.1.reverse
      simp only [beginAt,left,right,h1,h2.2,List.reverse_append,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.length_append,List.length_cons]
      omega
  · rw [h1,List.length_append] at hlt
    omega

end
end Theory.KitaevCut.Inset.Joint
