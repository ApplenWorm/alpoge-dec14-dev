module

public import P.M84332
import P.M69934

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K]
structure w696799 (G : Type) [Group G] (M : w322504.{0} K) extends v747052.w696799 G M.tov747052 where
  w553964 : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((hom g).app ι S) = w322504.w553964 S
variable {G G' : Type} [Group G] [Group G'] {M N P : w322504.{0} K}
def w696799.w392085 (a : w696799 G M) (g : G) (x : M.F) : M.F := w322504.w842033 (a.hom g) (a.w553964 g Unit) x
def w696799.comp (a : w696799 G M) (ρ : G' →* G) : w696799 G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  w553964 g := a.w553964 (ρ g)
@[simp] theorem w696799.w936682 (a : w696799 G M) (ρ : G' →* G) (g x) : (a.comp ρ).w392085 g x = a.w392085 (ρ g) x := rfl

structure w202324 (a : w696799 G M) (b : w696799 G N) extends w322504.w976979 M N where
  w163620 : ∀ g ι [Fintype ι] (S : M.Sub ι), w779923 ι ((a.hom g).app ι S) = (b.hom g).app ι (w779923 ι S)
structure w024512 (a : w696799 G M) (b : w696799 G N) where
  hom : M.tov747052.Hom N.tov747052
  w553964 : ∀ ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := N) (hom.app ι S) = w322504.w553964 S
  w163620 : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : w696799 G M} {b : w696799 G N} {c : w696799 G P}
def w202324.w392085 (d : w202324 a b) (x : M.F) : N.F := d.tow976979.w392085 x
def w024512.w392085 (i : w024512 a b) (x : M.F) : N.F := w322504.w842033 i.hom (i.w553964 Unit) x
theorem w061149 (φ : M.tov747052.Hom N.tov747052) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.w530411 B) = (φ.app ι A).w530411 (φ.app κ B) := φ.w077665 A B
def w024512.w954380 (i : w024512 a b) : w202324 a b where
  w779923 ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  w554937 := i.w553964
  w572680 ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.w169061 t A).ge
  le_comap t B := (i.hom.w884161 t B).le
  w718561 A B := w061149 i.hom A B
  w163620 := i.w163620
@[simp] theorem w024512.w768032 (i : w024512 a b) (x) : i.w954380.w392085 x = i.w392085 x := rfl
def w202324.trans (d : w202324 a b) (d' : w202324 b c) : w202324 a c where
  w779923 ι _ := (d'.w779923 ι).comp (d.w779923 ι)
  w554937 ι _ A := (d'.w554937 ι _).trans (d.w554937 ι A)
  w572680 ι _ := by simp [d.w572680, d'.w572680]
  map_le t A := (d'.map_le t _).trans ((d'.w779923 _).mono (d.map_le t A))
  le_comap t B := ((d'.w779923 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  w718561 A B := by simp [d.w718561, d'.w718561]
  w163620 g ι _ S := by simp [d.w163620, d'.w163620]
@[simp] theorem w202324.w719878 (d : w202324 a b) (d' : w202324 b c) (x) :
    (d.trans d').w392085 x = d'.w392085 (d.w392085 x) := rfl
def w024512.trans (i : w024512 a b) (i' : w024512 b c) : w024512 a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           w169061 t A := by simp [i.hom.w169061, i'.hom.w169061]
           w884161 t A := by simp [i.hom.w884161, i'.hom.w884161] }
  w553964 ι _ S := (i'.w553964 ι _).trans (i.w553964 ι S)
  w163620 g ι _ S := by simp [i.w163620, i'.w163620]
@[simp] theorem w024512.w719878 (i : w024512 a b) (i' : w024512 b c) (x) : (i.trans i').w392085 x = i'.w392085 (i.w392085 x) := rfl
def w024512.v419109 (a : w696799 G M) : w024512 a a where
  hom := { app ι _ := BoundedLatticeHom.id _, w169061 _ _ := rfl, w884161 _ _ := rfl }
  w553964 _ _ _ := rfl
  w163620 _ _ _ _ := rfl
@[simp] theorem w024512.w585309 (x) : (w024512.v419109 a).w392085 x = x := rfl
def w202324.v163401 (d : w202324 a b) (ρ : G' →* G) : w202324 (a.comp ρ) (b.comp ρ) :=
  { d.tow976979 with w163620 := fun g => d.w163620 (ρ g) }
def w024512.v163401 (i : w024512 a b) (ρ : G' →* G) : w024512 (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, w553964 := i.w553964, w163620 := fun g => i.w163620 (ρ g) }
@[simp] theorem w202324.w102110 (d : w202324 a b) (ρ : G' →* G) (x) : (d.v163401 ρ).w392085 x = d.w392085 x := rfl
@[simp] theorem w024512.w102110 (i : w024512 a b) (ρ : G' →* G) (x) : (i.v163401 ρ).w392085 x = i.w392085 x := rfl

theorem w696799.w312175 (x : M.F) : a.w392085 1 x = x := w560912.ext (funext fun _ => a.one Unit _)
theorem w696799.w444935 (g h) (x : M.F) : a.w392085 (g * h) x = a.w392085 g (a.w392085 h x) :=
  w560912.ext (funext fun _ => a.mul g h Unit _)
theorem w202324.w861383 (d : w202324 a b) (g x) : d.w392085 (a.w392085 g x) = b.w392085 g (d.w392085 x) :=
  w560912.ext (funext fun _ => d.w163620 g Unit _)
theorem w024512.w861383 (i : w024512 a b) (g x) : i.w392085 (a.w392085 g x) = b.w392085 g (i.w392085 x) :=
  w560912.ext (funext fun _ => i.w163620 g Unit _)
theorem w794493 (d : w322504.w976979 M N) : N.v296260 = M.v296260 := by
  rw [w322504.v296260, w322504.v296260, ← d.w554937 Unit ⊤, d.w572680]
section w568926
variable (φ : M.tov747052.Hom N.tov747052) (h : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
theorem w673103 : Isometry (w322504.w842033 φ h) := w322504.w483992 φ h
theorem w314965 (x y) : w530770 (w322504.w842033 φ h x) (w322504.w842033 φ h y) = w530770 x y := w322504.w314965 φ h x y
theorem w438667 (x) : w225675 (w322504.w842033 φ h x) = w225675 x := (w560912.w023146 _ _ _ x x).2
theorem w127528 (x y) : w322504.w842033 φ h (x ⊞₂ y) = w322504.w842033 φ h x ⊞₂ w322504.w842033 φ h y := w322504.w127528 φ h x y
theorem w919229 (t : ℝ≥0) (x) : w322504.w842033 φ h (t • x) = t • w322504.w842033 φ h x := w560912.w903514 _ _ _ t x
theorem w608777 : w322504.w842033 φ h 0 = 0 := w322504.w608777 φ h
theorem w028751 (x) : (w322504.w842033 φ h x).v463997 = x.v463997 := w322504.w028751 φ h x
theorem w778365 (S) : w322504.w842033 φ h (w560912.v777704 S) = w560912.v777704 (φ.app Unit S) := w560912.w051598 _ _ _ S
theorem w612431 (A x) : w322504.w842033 φ h (w560912.v311397 A x) = w560912.v311397 A (w322504.w842033 φ h x) :=
  w560912.w444383 _ _ _ A x
theorem w253856 {x y} : w560912.w880964 (w322504.w842033 φ h x) (w322504.w842033 φ h y) ↔ w560912.w880964 x y := w322504.w699730 φ h
theorem w391645 {x y z} :
    w560912.w746031 (w322504.w842033 φ h x) (w322504.w842033 φ h y) (w322504.w842033 φ h z) ↔ w560912.w746031 x y z := by
  refine forall_congr' fun t => ?_
  rw [w560912.w911999, w560912.w911999, w322504.w829031, ← w778365 φ h, w314965, w314965]
end w568926
section w390253
variable (d : w322504.w976979 M N)
theorem w501434 (x y) : w530770 x y ≤ w530770 (d.w392085 x) (d.w392085 y) := (w560912.w023146 _ _ _ x y).1
theorem w305770 (x) : w225675 (d.w392085 x) = w225675 x := (w560912.w023146 _ _ _ x x).2
theorem w704508 : LipschitzWith 1 d.w392085 := w560912.w670827 _ (d.w554937 Unit) (d.w572680 Unit)
theorem w823820 (t : ℝ≥0) (x) : d.w392085 (t • x) = t • d.w392085 x := w560912.w903514 _ _ _ t x
theorem w321507 (x) : (d.w392085 x).v463997 = x.v463997 := w560912.w274516 _ _ _ x
theorem w524952 (x) : (d.w392085 x).v008408 = x.v008408 := w560912.w311355 _ _ _ x
theorem w739792 {x y} (h : w530770 (d.w392085 x) (d.w392085 y) ≤ w530770 x y) : d.w392085 (x ⊞₂ y) = d.w392085 x ⊞₂ d.w392085 y :=
  w560912.w749858 _ _ _ x y (h.antisymm (w501434 d x y))
theorem w350751 {x y} (h : w560912.w880964 (d.w392085 x) (d.w392085 y)) : w560912.w880964 x y := by
  obtain ⟨hn, hi, -⟩ := w098175 h
  rw [w305770, w305770] at hn
  rw [w305770] at hi
  exact w097547 hn (hi ▸ w501434 d x y)
theorem w033369 {x x' z} (h : w560912.w880964 (d.w392085 x) (d.w392085 x')) (hz : w560912.w746031 x x' z) :
    w560912.w746031 (d.w392085 x) (d.w392085 x') (d.w392085 z) ∧ w530770 (d.w392085 z) (d.w392085 x) = w530770 z x ∧
      w530770 (d.w392085 z) (d.w392085 x') = w530770 z x' := by
  have h₀ := ((w350751 d h).w584887 z).1 hz
  have h₁ := h.w572674 (d.w392085 z)
  have h₂ := w501434 d z x
  have h₃ := w501434 d z x'
  exact ⟨(h.w584887 _).2 (by linarith), by linarith, by linarith⟩
end w390253
theorem w353390 {L : Type*} [w694147 L] {x x' n n' : w560912 L} (hx : w560912.w880964 x x') (hn : w560912.w880964 n n')
    (h : w560912.w746031 n n' x) (h' : w560912.w746031 n n' x') : w560912.w746031 x x' n ∧ w560912.w746031 x x' n' := by
  have h₁ := (hn.w584887 x).1 h
  have h₂ := (hn.w584887 x').1 h'
  have h₃ := hx.w572674 n
  have h₄ := hx.w572674 n'
  rw [w044525 x, w044525 x] at h₁
  rw [w044525 x', w044525 x'] at h₂
  exact ⟨(hx.w584887 n).2 (by linarith), (hx.w584887 n').2 (by linarith)⟩

structure v011500 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : w322504.{0} K
  a : w696799 G M
  one : M.v296260 = 1
@[reducible] def v011500.v163401 (O : v011500 K G) (ρ : G' →* G) : v011500 K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure w456370 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : v011500 K G
  tgt : v011500 K G
  d : w202324 src.a tgt.a
@[reducible] def w456370.v163401 (S : w456370 K G) (ρ : G' →* G) : w456370 K G' := ⟨S.src.v163401 ρ, S.tgt.v163401 ρ, S.d.v163401 ρ⟩
@[reducible] def v011500.w767405 (O : v011500 K G) : w456370 K G := ⟨O, O, (w024512.v419109 O.a).w954380⟩
structure Ext (S T : w456370 K G) where
  i : w024512 S.src.a T.src.a
  i' : w024512 S.tgt.a T.tgt.a
  comm : ∀ x, T.d.w392085 (i.w392085 x) = i'.w392085 (S.d.w392085 x)
def Ext.v419109 (S : w456370 K G) : Ext S S := ⟨w024512.v419109 _, w024512.v419109 _, fun _ => rfl⟩
def Ext.trans {S T U : w456370 K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.v163401 {S T : w456370 K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.v163401 ρ) (T.v163401 ρ) :=
  ⟨E.i.v163401 ρ, E.i'.v163401 ρ, E.comm⟩
def v088131 (a : w696799 G M) : Prop :=
  ∀ u : M.F, (∀ g, a.w392085 g u = u) → ∃ (N : w322504.{0} K) (φ : M.tov747052.Hom N.tov747052)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A) (u' : N.F),
    w560912.w880964 (w322504.w842033 φ (h Unit) u) u' ∧ ∀ x, w560912.w746031 (w322504.w842033 φ (h Unit) u) u' (w322504.w842033 φ (h Unit) x)

end w357961.w080701
