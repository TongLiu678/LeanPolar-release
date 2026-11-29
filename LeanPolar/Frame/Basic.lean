module

public import LeanPolar.Jones.InducedMueller

/-!
# Frame-indexed polarization maps

The numerical entries of a Stokes or Mueller object are meaningful only
relative to a transverse polarization reference frame.  This module keeps the
frame as a type parameter.  A map with type `MuellerMap A B` consumes a Stokes
state expressed in frame `A` and produces one expressed in frame `B`; two maps
can be composed only when the intermediate frame types agree.

The frame types themselves are intentionally abstract.  A downstream optical
model can use a marker type for each physical frame and provide the proved
change-of-basis maps it needs.  The type index prevents accidental composition
of maps whose input/output frames do not match, while the matrix field keeps
the interface executable and compatible with the existing LeanPolar action.
-/

@[expose] public section

namespace LeanPolar

universe u v w

/-- A Stokes coordinate tuple together with the frame in which it is expressed. -/
@[ext]
structure StokesVector (Frame : Type u) where
  state : Stokes

namespace StokesVector

variable {A : Type u}

@[simp] theorem state_mk (s : Stokes) :
    (StokesVector.mk (Frame := A) s).state = s := rfl

/-- Physical admissibility of a frame-indexed Stokes value. -/
def Physical (s : StokesVector A) : Prop := s.state.Physical

@[simp] theorem physical_mk (s : Stokes) :
    Physical (StokesVector.mk (Frame := A) s) ↔ s.Physical := Iff.rfl

end StokesVector

/-- A Jones map between two (possibly different) polarization frames. -/
structure JonesMap (Input : Type u) (Output : Type v) where
  matrix : JonesMat

namespace JonesMap

variable {A : Type u} {B : Type v} {C : Type w}

/-- Apply a frame-indexed Jones map to a frame-indexed Stokes state. -/
noncomputable def act (J : JonesMap A B) (s : StokesVector A) : StokesVector B :=
  ⟨JonesMat.actStokes J.matrix s.state⟩

/-- Sequential Jones composition.  The rightmost map acts first. -/
def comp (J₂ : JonesMap B C) (J₁ : JonesMap A B) : JonesMap A C :=
  ⟨J₂.matrix * J₁.matrix⟩

/-- Identity Jones map for a frame. -/
def identity (A : Type u) : JonesMap A A :=
  ⟨1⟩

@[simp]
theorem act_apply (J : JonesMap A B) (s : StokesVector A) :
    (act J s).state = JonesMat.actStokes J.matrix s.state := rfl

@[simp]
theorem act_comp (J₂ : JonesMap B C) (J₁ : JonesMap A B) (s : StokesVector A) :
    act (comp J₂ J₁) s = act J₂ (act J₁ s) := by
  apply StokesVector.ext
  exact JonesMat.actStokes_mul J₁.matrix J₂.matrix s.state

@[simp]
theorem act_identity (s : StokesVector A) : act (identity A) s = s := by
  apply StokesVector.ext
  exact JonesMat.actStokes_one s.state

@[simp]
theorem act_physical (J : JonesMap A B) (s : StokesVector A)
    (hs : s.Physical) : (act J s).Physical := by
  exact JonesMat.actStokes_physical J.matrix s.state hs

end JonesMap

/-- A Mueller map between two (possibly different) polarization frames. -/
structure MuellerMap (Input : Type u) (Output : Type v) where
  matrix : MuellerMatrix

namespace MuellerMap

variable {A : Type u} {B : Type v} {C : Type w}

/-- Apply a frame-indexed Mueller map to a frame-indexed Stokes state. -/
noncomputable def act (M : MuellerMap A B) (s : StokesVector A) : StokesVector B :=
  ⟨M.matrix.act s.state⟩

/-- Sequential Mueller composition.  The rightmost map acts first. -/
def comp (M₂ : MuellerMap B C) (M₁ : MuellerMap A B) : MuellerMap A C :=
  ⟨M₂.matrix * M₁.matrix⟩

/-- Identity Mueller map for a frame. -/
def identity (A : Type u) : MuellerMap A A :=
  ⟨1⟩

@[simp]
theorem act_apply (M : MuellerMap A B) (s : StokesVector A) :
    (act M s).state = M.matrix.act s.state := rfl

@[simp]
theorem act_comp (M₂ : MuellerMap B C) (M₁ : MuellerMap A B) (s : StokesVector A) :
    act (comp M₂ M₁) s = act M₂ (act M₁ s) := by
  apply StokesVector.ext
  exact MuellerMatrix.act_mul M₂.matrix M₁.matrix s.state

@[simp]
theorem act_identity (s : StokesVector A) : act (identity A) s = s := by
  apply StokesVector.ext
  exact MuellerMatrix.act_one s.state

end MuellerMap

namespace JonesMap

variable {A : Type u} {B : Type v} {C : Type w}

/-- The Mueller map induced by a Jones map, retaining its frame indices. -/
noncomputable def toMueller (J : JonesMap A B) : MuellerMap A B :=
  ⟨inducedMueller J.matrix⟩

@[simp]
theorem toMueller_apply (J : JonesMap A B) (s : StokesVector A) :
    (MuellerMap.act (toMueller J) s).state = (act J s).state := by
  exact inducedMueller_act J.matrix s.state

@[simp]
theorem toMueller_comp (J₂ : JonesMap B C) (J₁ : JonesMap A B) :
    toMueller (comp J₂ J₁) = MuellerMap.comp (toMueller J₂) (toMueller J₁) := by
  cases J₂ with
  | mk J₂ =>
    cases J₁ with
    | mk J₁ =>
      simp [toMueller, comp, MuellerMap.comp, inducedMueller_mul]

@[simp]
theorem toMueller_identity (A : Type u) :
    toMueller (identity A) = MuellerMap.identity A := by
  simp [toMueller, identity, MuellerMap.identity, inducedMueller_one]

end JonesMap

/-! ## Small typed examples

These examples use abstract marker types rather than claiming that every
laboratory frame is globally canonical.  The successful example demonstrates
the intended composition order; a map with output `FrameB` cannot be composed
after a map requiring `FrameC` because the types do not unify.
-/

namespace FrameExamples

inductive FrameA
inductive FrameB
inductive FrameC

def first : JonesMap FrameA FrameB := ⟨1⟩
def second : JonesMap FrameB FrameC := ⟨1⟩

example (s : StokesVector FrameA) :
    JonesMap.act (JonesMap.comp second first) s =
      JonesMap.act second (JonesMap.act first s) := by
  simp

example :
    MuellerMap.comp
      (MuellerMap.identity FrameB)
      (MuellerMap.identity FrameB) =
      MuellerMap.identity FrameB := by
  simp [MuellerMap.comp, MuellerMap.identity]

end FrameExamples

end LeanPolar
