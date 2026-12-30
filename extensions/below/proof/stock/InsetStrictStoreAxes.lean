import InsetStrictStoreAccurate

/-!
# Coordinates of the five blocks, with the two delays kept separate
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
noncomputable section

abbrev Site (n : ℕ) := Part (Fin n)
variable {n : ℕ}

def address : Site n → Address
  | .A k => .A k
  | .B k => .B k
  | .C k => .C k
  | .Y => .Y
  | .X => .X
  | .F k => .F k

def number : Site n → Idx n
  | .A k => ⟨k,by omega⟩
  | .B k => ⟨n+k,by omega⟩
  | .C k => ⟨2*n+k,by omega⟩
  | .Y => ⟨3*n,by omega⟩
  | .X => ⟨3*n+1,by omega⟩
  | .F k => ⟨3*n+2+k,by omega⟩

def decode (i : Idx n) : Site n :=
  if h : i.val < n then .A ⟨i, h⟩ else
  if _ : i.val < 2*n then .B ⟨i-n,by omega⟩ else
  if _ : i.val < 3*n then .C ⟨i-2*n,by omega⟩ else
  if _ : i.val = 3*n then .Y else
  if _ : i.val = 3*n+1 then .X else .F ⟨i-(3*n+2),by omega⟩

theorem number_decode (i : Idx n) : number (decode i) = i := by
  unfold decode
  split_ifs <;> apply Fin.ext <;> simp only [number] <;> omega

theorem addr_number (i : Site n) : addr n (number i) = address i := by
  cases i <;> simp [number,address]

theorem number_inj : Function.Injective (@number n) := by
  intro i j h
  have he := congrArg (fun k : Idx n => addr n k) h
  rw [addr_number,addr_number] at he
  cases i <;> cases j <;> simp_all only [address,Part.A.injEq,Part.B.injEq,Part.C.injEq,
    Part.F.injEq,Fin.val_inj] <;> contradiction

theorem decode_number (i : Site n) : decode (number i) = i :=
  number_inj (number_decode _)

theorem cover (i : Idx n) : ∃ k : Site n, i = number k := ⟨decode i,(number_decode _).symm⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E] (B : Module.Basis (Fin n) ℝ E)

def read (x : Vec E) : Site n → ℝ
  | .A i => B.equivFun x.1 i
  | .B i => B.equivFun x.2.1 i
  | .C i => B.equivFun x.2.2.1 i
  | .Y => x.2.2.2.1
  | .X => x.2.2.2.2.1
  | .F i => B.equivFun x.2.2.2.2.2 i

def fill (x : Idx n → ℝ) : Vec E :=
  (B.equivFun.symm (fun i => x (number (.A i))),
   B.equivFun.symm (fun i => x (number (.B i))),
   B.equivFun.symm (fun i => x (number (.C i))),
   x (number .Y), x (number .X), B.equivFun.symm (fun i => x (number (.F i))))

def axesEquiv : Vec E ≃ₗ[ℝ] (Idx n → ℝ) where
  toFun x i := read B x (decode i)
  invFun := fill B
  left_inv := by
    intro x
    simp [fill,decode_number,read]
  right_inv := by
    intro x
    funext i
    obtain ⟨k,rfl⟩ := cover i
    simp only [decode_number]
    cases k <;> simp only [read,fill,LinearEquiv.apply_symm_apply]
  map_add' := by
    intro x y
    funext i
    rw [Pi.add_apply]
    cases decode i <;> simp [read]
  map_smul' := by
    intro r x
    funext i
    rw [Pi.smul_apply]
    cases decode i <;> simp [read]

def axes : Module.Basis (Idx n) ℝ (Vec E) := Module.Basis.ofEquivFun (axesEquiv B)

theorem read_axes (x : Vec E) (k : Site n) :
    (axes B).equivFun x (number k) = read B x k := by
  rw [axes,Module.Basis.equivFun_ofEquivFun]
  change read B x (decode (number k)) = _
  rw [decode_number]

def state : Site n → Vec E
  | .A k => (B k,0,0,0,0,0)
  | .B k => (0,B k,0,0,0,0)
  | .C k => (0,0,B k,0,0,0)
  | .Y => (0,0,0,1,0,0)
  | .X => (0,0,0,0,1,0)
  | .F k => (0,0,0,0,0,B k)

theorem axes_at (k : Site n) : axes B (number k) = state B k := by
  apply (axes B).equivFun.injective
  funext j
  obtain ⟨i,rfl⟩ := cover j
  rw [Module.Basis.equivFun_self,read_axes]
  cases k <;> cases i <;>
    simp [number_inj.eq_iff,read,state,Module.Basis.equivFun_self]

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
