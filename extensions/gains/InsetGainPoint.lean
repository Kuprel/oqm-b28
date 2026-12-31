import InsetGainParamsL00
import InsetGainParamsR00
import InsetGainParamsR01
import InsetGainParamsL10
import InsetGainParamsR10
import InsetGainParamsR11
import InsetGainReduction
import InsetGainControls
import InsetStoreTransport

/-!
# Two derivative changes from six pairs of checks
-/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.Inset.Machine.Gain
open Machine.Storage (eps)
open Guard Ends.Automata Machine.Dyadic
noncomputable section

structure Pass (c : Config) (D : Data) : Prop where
  cost : ∀ i < c.n+2, test c.d c.n D i = true
  update : ∀ k < c.n, c.testMaps D k = true

def V0 := v0.s.W 83 (v0.weight 83)

def runs0 : Runs V0 := sound0.runs _

def first0 : Rate := ⟨4047,4000,110⟩
def other0 : Rate := ⟨4047,4000,116⟩
def D0 (f : Bool) := if f then R01 else R00

theorem certL00 (a : Pass cfgL00 L00) : Certified 1198 1201 L00 :=
  ⟨by decide,by decide,by decide,initialL00,a.cost⟩

theorem matchedL00 (a : Pass cfgL00 L00) : Inspected cfgL00 L00 := by
  refine ⟨?_,vectorsL00,a.update⟩
  change first0.Good
  constructor <;> norm_num [Rate.rad,first0]

theorem certR00 (a : Pass cfgR00 R00) : Certified 1198 1200 R00 :=
  ⟨by decide,by decide,by decide,initialR00,a.cost⟩

theorem matchedR00 (a : Pass cfgR00 R00) : Inspected cfgR00 R00 := by
  refine ⟨?_,vectorsR00,a.update⟩
  change other0.Good
  constructor <;> norm_num [Rate.rad,other0]

theorem certR01 (a : Pass cfgR01 R01) : Certified 1198 1200 R01 :=
  ⟨by decide,by decide,by decide,initialR01,a.cost⟩

theorem matchedR01 (a : Pass cfgR01 R01) : Inspected cfgR01 R01 := by
  refine ⟨?_,vectorsR01,a.update⟩
  change other0.Good
  constructor <;> norm_num [Rate.rad,other0]

theorem evidence0 (a : Pass cfgL00 L00) (b : Pass cfgR00 R00) (c : Pass cfgR01 R01) :
    Evidence mix0 first0 other0 L00 D0 where
  rad := rfl
  top := by norm_num [first0,Rate.rad]
  l := by norm_num [first0,Rate.limit]
  u := by norm_num [other0,Rate.limit]
  left := certL00 a
  right := fun f => by cases f;exact certR00 b;exact certR01 c
  first := rfl
  second := rfl
  zero := fun f => by cases f <;> rfl
  one := fun f => by cases f <;> rfl
  checkL := matchedL00 a
  checkR := fun f => by cases f;exact matchedR00 b;exact matchedR01 c

theorem change0 (a : Pass cfgL00 L00) (b : Pass cfgR00 R00) (c : Pass cfgR01 R01) :
    SmallChange (12943/100000) 1.01175 WindowPoint.low.K start₁ V0 := by
  have h := (evidence0 a b c).change accepted sound0 ZeroRun.checked checked0 Storage.prepared
  have hr : first0.rad = 1.01175 := by norm_num [first0,Rate.rad]
  have ht : first0.limit+other0.limit = WindowPoint.low.K := by
    norm_num [first0,other0,Rate.limit,WindowPoint.low]
  rw [hr,ht] at h
  exact h

def V1 := v1.s.W 83 (v1.weight 83)

def runs1 : Runs V1 := sound1.runs _

def first1 : Rate := ⟨81,80,164⟩
def other1 : Rate := ⟨81,80,170⟩
def D1 (f : Bool) := if f then R11 else R10

theorem certL10 (a : Pass cfgL10 L10) : Certified 1198 1201 L10 :=
  ⟨by decide,by decide,by decide,initialL10,a.cost⟩

theorem matchedL10 (a : Pass cfgL10 L10) : Inspected cfgL10 L10 := by
  refine ⟨?_,vectorsL10,a.update⟩
  change first1.Good
  constructor <;> norm_num [Rate.rad,first1]

theorem certR10 (a : Pass cfgR10 R10) : Certified 1198 1200 R10 :=
  ⟨by decide,by decide,by decide,initialR10,a.cost⟩

theorem matchedR10 (a : Pass cfgR10 R10) : Inspected cfgR10 R10 := by
  refine ⟨?_,vectorsR10,a.update⟩
  change other1.Good
  constructor <;> norm_num [Rate.rad,other1]

theorem certR11 (a : Pass cfgR11 R11) : Certified 1198 1200 R11 :=
  ⟨by decide,by decide,by decide,initialR11,a.cost⟩

theorem matchedR11 (a : Pass cfgR11 R11) : Inspected cfgR11 R11 := by
  refine ⟨?_,vectorsR11,a.update⟩
  change other1.Good
  constructor <;> norm_num [Rate.rad,other1]

theorem evidence1 (a : Pass cfgL10 L10) (b : Pass cfgR10 R10) (c : Pass cfgR11 R11) :
    Evidence mix1 first1 other1 L10 D1 where
  rad := rfl
  top := by norm_num [first1,Rate.rad]
  l := by norm_num [first1,Rate.limit]
  u := by norm_num [other1,Rate.limit]
  left := certL10 a
  right := fun f => by cases f;exact certR10 b;exact certR11 c
  first := rfl
  second := rfl
  zero := fun f => by cases f <;> rfl
  one := fun f => by cases f <;> rfl
  checkL := matchedL10 a
  checkR := fun f => by cases f;exact matchedR10 b;exact matchedR11 c

theorem change1 (a : Pass cfgL10 L10) (b : Pass cfgR10 R10) (c : Pass cfgR11 R11) :
    SmallChange (12943/100000) 1.0125 WindowPoint.high.K start₁ V1 := by
  have h := (evidence1 a b c).change accepted sound1 ZeroRun.checked checked1 Storage.prepared
  have hr : first1.rad = 1.0125 := by norm_num [first1,Rate.rad]
  have ht : first1.limit+other1.limit = WindowPoint.high.K := by
    norm_num [first1,other1,Rate.limit,WindowPoint.high]
  rw [hr,ht] at h
  exact h

end
end Theory.KitaevCut.Inset.Machine.Gain
