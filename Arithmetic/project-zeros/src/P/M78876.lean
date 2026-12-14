module
public import P.M97710

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure w823327 (T : v556251) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : w961244.{0} ℤ
  w874907 : w924590.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.tov747052.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], w874907.tov747052.Sub κ ≃o Q.tov747052.Sub κ
  w471810 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ w937777 T ω S
  w549798 : ∀ {κ : Type} [Fintype κ] (A B : Q.tov747052.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  w041358 : ∀ {κ : Type} [Fintype κ] (A B : w874907.tov747052.Sub κ), Q.rel (iso κ A) (iso κ B) = w874907.rel A B
  w551462 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.tov747052.Sub κ),
    J κ' (A.map t) = w796711 T ω (tov129527 t) (J κ A)
  w906941 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.tov747052.Sub κ'),
    J κ (B.v663963 t) = w121190 T ω (tov129527 t) (J κ' B)
  w782324 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.tov747052.Sub κ) (B : Q.tov747052.Sub κ'),
    J (κ ⊕ κ') (A.w530411 B) = ((J κ A).w530411 (J κ' B)).map (w805286 (Equiv.sumProdDistrib κ κ' D).symm)
  w330436 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : w874907.tov747052.Sub κ),
    J κ' (iso κ' (A.map t)) = w796711 T ω t (J κ (iso κ A))
  w300624 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : w874907.tov747052.Sub κ'),
    J κ (iso κ (B.v663963 t)) = w121190 T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : w874907.tov747052.Sub κ),
    iso κ' (A.map (tov129527 t)) = (iso κ A).map t
  w798789 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : w874907.tov747052.Sub κ'),
    iso κ (B.v663963 (tov129527 t)) = (iso κ' B).v663963 t
  w091240 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : w874907.tov747052.Sub κ) (B : w874907.tov747052.Sub κ'),
    iso (κ ⊕ κ') (A.w530411 B) = (iso κ A).w530411 (iso κ' B)

theorem w541476 (T : v556251) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (w823327 T ω f) := by
  classical
  exact ⟨{
    Q := w923866 ω T f hf
    w874907 := w393868 ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (w426690 ω T κ) (fun _ _ => w147278 ω T)
    iso := fun κ _ => w616030 ω T κ
    w471810 := fun S => by
      convert w325472 ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    w549798 := fun A B => w263674 ω T hf A B
    w041358 := fun _ _ => rfl
    w551462 := fun t A => w800124 ω T t A
    w906941 := fun t B => w683194 ω T t B
    w782324 := fun A B => w380555 ω T A B
    w330436 := fun t A => w724818 ω T t A
    w300624 := fun t B => w517935 ω T t B
    iso_map := fun t A => w787601 ω T t A
    w798789 := fun t B => w498004 ω T t B
    w091240 := fun A B => w585464 ω T A B }⟩

end w883580.Field
