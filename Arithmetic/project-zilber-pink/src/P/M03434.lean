module

public import P.M80787

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w924590 (R : Type) [CommRing R] extends v747052.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], tov747052.Sub ι → tov747052.Sub ι → ℝ≥0∞
  w644840 : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, A ≤ B → rel A B = 0
  w961613 : ∀ {ι} [Fintype ι] (A B : tov747052.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : tov747052.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : tov747052.Sub ι) (B : tov747052.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.v663963 t)

structure w924590.v875870 {R : Type} [CommRing R] (M : w924590.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.tov747052.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.tov747052.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure w961244 (R : Type) [CommRing R] extends w924590.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, rel A B = 0 → A ≤ B
  complete : tow924590.v875870

structure w322504 (R : Type) [CommRing R] extends w961244.{u} R where
  fin : rel (⊤ : tov747052.Sub Unit) ⊥ ≠ ∞

structure w433160 {R : Type} [CommRing R] (M : v747052.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  w644840 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  w961613 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.v663963 t)
@[reducible] def w924590.v376620 {R : Type} [CommRing R] (M : v747052.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : w433160 M rel) :
    w924590.{u} R where
  tov747052 := M
  rel := rel
  w644840 := h.w644840
  w961613 := h.w961613
  rel_add := h.rel_add
  rel_map := h.rel_map
structure w788805 {R : Type} [CommRing R] (M : w924590.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.tov747052.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.v875870
  fin : M.rel (⊤ : M.tov747052.Sub Unit) ⊥ ≠ ∞
@[reducible] def w322504.v376620 {R : Type} [CommRing R] (M : w924590.{u} R) (h : w788805 M) :
    w322504.{u} R where
  tow924590 := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end w357961
