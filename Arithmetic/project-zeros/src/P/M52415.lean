module

public import P.M64373

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure v747052 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [w517436 : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (v089970 W t) ∈ D κ
  w570603 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (v089970 W t) ∈ D ι
attribute [instance] v747052.w517436 v747052.mod

namespace v747052
variable {R : Type} [CommRing R] (M : v747052.{u} R)
theorem v857113 (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.w570603 (0 : Matrix ι ι R) (M.bot_mem ι)
  rwa [w603256, Submodule.comap_zero] at h
theorem w924240 {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    w530411 A B ∈ M.D (ι ⊕ κ) := by
  have h₁ := M.w570603 (w996693 R (Sum.inl : ι → ι ⊕ κ)) hA
  have h₂ := M.w570603 (w996693 R (Sum.inr : κ → ι ⊕ κ)) hB
  rw [w747602] at h₁ h₂
  exact M.inf_mem h₁ h₂
theorem v884146 {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.v857113 ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.v857113 ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (v089970 M.W t), M.map_mem t A.2⟩
def Sub.v663963 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (v089970 M.W t), M.w570603 t B.2⟩
def Sub.w530411 (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨w357961.w530411 A.1 B.1, M.w924240 A.2 B.2⟩
theorem w760036 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.v884146 fun j => by
    have h := M.w570603 (w996693 R fun i : ι => (i, j)) (A j).2
    rwa [w747602] at h
def Sub.v361912 {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), w760036 A⟩
theorem v027533 (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.v884146 fun i => by
    have h := M.w570603 (w996693 R fun _ : Unit => i) U.2
    rw [w747602] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), v027533 ι U⟩
def Sub.v345744 (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : v747052.{u} R) (N : v747052.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.v663963 t) = (app κ B).v663963 t
structure v341837 (M : v747052.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.v663963 t) (B.v663963 t)
end v747052
namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R}
inductive v968609 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → v968609 𝒰 Unit U
  | bot (ι) [Fintype ι] : v968609 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : v968609 𝒰 ι A → v968609 𝒰 ι B → v968609 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : v968609 𝒰 ι A → v968609 𝒰 ι B → v968609 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : v968609 𝒰 ι A → v968609 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : v968609 𝒰 κ B → v968609 𝒰 ι (B.v663963 t)
end v747052
structure v747052.w696799 {R : Type} [CommRing R] (G : Type) [Group G] (M : v747052.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure w520108 (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (v089970 W t) ∈ D κ
  w570603 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (v089970 W t) ∈ D ι
@[reducible] def v747052.v376620 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : w520108 R W D) : v747052.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  w570603 := h.w570603

end w357961
