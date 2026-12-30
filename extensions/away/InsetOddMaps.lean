import InsetOddIndex

/-!
# The packed transition maps encode the two recursions
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Guard Shell Matrix KitaevCheck Vault
noncomputable section

variable {I J : Type} {m n d : ℕ} (s : Side)

theorem zero {r : Index I m} {q : Index J n} : Reads r q 0 0 d := by
  intro i j
  simp

theorem unit (h : 0 < s.unit) :
    Reads (ord n) (ord n) 1 (ident s) (t s) := by
  have ht : 0 < t s := Nat.mul_pos h (by decide)
  intro i j
  by_cases H : i=j
  · subst j; simp [ord,ident,ht.ne']
  · simp [ord,ident,Fin.val_inj,H]

theorem wt (h : 0 < s.unit) :
    Reads (ord n) (ord n) (s.weighted n)ᵀ (y s) (t s) := by
  intro i j
  simp [Shell.Side.weighted,y,ord,t,u]
  field_simp
  norm_num

theorem trans (c : Bool) :
    Reads (ord n) (ord n) ((s.basis n).trans c)ᵀ (act s c) (t s) := by
  intro i j
  simp [Shell.Side.basis,act,ord,t,u]
  field_simp

theorem pick (c : Bool) {A : Matrix (Fin n) (Fin n) ℝ} {Z : Rect}
    (h : Reads (ord n) (ord n) A Z d) :
    Reads (ord n) (extra n) (feed c A) (select n c Z) d := by
  have small (j : Fin n) : j.val+1 < n+1 := by omega
  have big (j : Fin n) : ¬n + j.val + 1 < n+1 := by omega
  have sub (j : Fin n) : n+j.val+1-(n+1)=j.val := by omega
  unfold Reads at h
  rintro i (_|⟨(_|_),j⟩) <;> cases c <;>
    simp [select,cols2,extra,feed,h,ord,small,big,sub]

theorem hub_ok (n : ℕ) (h : 0 < s.unit) :
    Reads (state n) (localIndex n) (parent (s.basis n)) (hub n s) (t s) :=
  blocks ((root n s h).expand (by decide : 0 < u)) zero zero (unit s h)

theorem limb_ok (n : ℕ) (h : 0 < s.unit) (c : Bool) :
    Reads (state n) (localIndex n) (kid (s.basis n) (s.weighted n) c) (limb n s c) (t s) :=
  blocks (pick c (unit s h)) zero (pick c (wt s h)) (trans s c)

theorem out (n : ℕ) :
    Reads (state n) (state n) (pay (s.basis n)) (output n s) u := by
  unfold output
  rw [show (0 : Rect) = cols2 n 0 0 by funext i j; simp [cols2]]
  apply blocks zero zero
  · intro i j; simp [cols2]
  · intro i j
    simp [Shell.Side.basis,ord,u]

theorem price (h : 0 < s.unit) :
    Reads (localIndex n) (localIndex n) (fee (Fin n)) (loss s) (f s) := by
  have ht : (t s:ℝ) ≠ 0 := by unfold t u; positivity
  rintro ((_ | ⟨(_|_),i⟩)|i) ((_ | ⟨(_|_),j⟩)|j) <;>
    simp [fee,loss,f,localIndex,extra,both,ord,u]
  field_simp
  ring

theorem border (n : ℕ) (h : 0 < s.unit) :
    Reads (ord n) (ord n) (fence (s.basis n)) (pin s) (f s) := by
  have hf : 0 < f s := by unfold f t u; positivity
  intro i j
  simp [fence,pin,ord,Shell.Side.basis]
  split_ifs <;> simp_all
  field_simp

end
end Theory.KitaevCut.Inset.Machine.Odd
