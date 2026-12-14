module

public import P.M96269

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M N : v747052.{u} R} {ι : Type} [hι : Fintype ι]

structure w088924 (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.v663963 t ∈ C ι

theorem w922635 (𝒰 : Set (M.Sub Unit)) : w088924 fun ι _ => {A | v968609 𝒰 ι A} where
  bot ι _ := v968609.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace w088924
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem v674953 (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : w088924 C)
include h

theorem w627219 :
    w520108 R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, w085660⟩ ⟨hb, w231710⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf w085660 w231710⟩
  sup_mem := fun ⟨ha, w085660⟩ ⟨hb, w231710⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup w085660 w231710⟩
  map_mem t := fun ⟨ha, w085660⟩ => ⟨M.map_mem t ha, fun {_} => h.map t w085660⟩
  w570603 := by
    rintro ι κ i₁ _ t B ⟨hb, w231710⟩
    refine ⟨M.w570603 t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t w231710

def v956908 : v747052.{u} R :=
  v747052.v376620 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.w627219

def v926054 : h.v956908.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  w169061 _ _ := rfl
  w884161 _ _ := rfl

theorem v789748 : Set.range (h.v926054.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (v674953 A).2 hA⟩, rfl⟩⟩

theorem w634233 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : v968609 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.v956908 where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (v674953 _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.w107827 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.w102243 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.w922136 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.w696044 (ι := ι)) :) }
  w169061 t A := Subtype.ext (congrArg Subtype.val (φ.w169061 t A) :)
  w884161 t A := Subtype.ext (congrArg Subtype.val (φ.w884161 t A) :)
end w088924

theorem Hom.w110345 (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    w088924 fun ι _ => {B | ∃ A, v968609 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, v968609.bot ι, φ.w696044⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.w102243, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.w107827, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.w169061, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.v663963 t, hB.comap t, by rw [φ.w884161, e]⟩

theorem Hom.w146985 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : v968609 𝒰 ι B) :
    ∃ A, v968609 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.w110345 𝒱).w634233 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end v747052

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem w594361 (h : v747052.w088924 C) :
    v747052.w088924 fun ι _ => w919496.v510590 (L := M.Sub ι) (C ι) where
  bot ι _ := w919496.w897119 _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := w919496.w323846 (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := w919496.w954965 (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (w922967 t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.v663963 t, h.comap t hB, (w362001 t A B).trans_lt hAB⟩

theorem w607099 (h : v747052.w088924 C) :
    w433160 h.v956908 fun A B => M.rel (h.v926054.app _ A) (h.v926054.app _ B) where
  w644840 hAB := M.w644840 (h.v926054.mono hAB)
  w961613 A B := (h.v926054.w102243 A B).symm ▸ M.w961613 _ _
  rel_add hCB hBA := M.rel_add (h.v926054.mono hCB) (h.v926054.mono hBA)
  rel_map t A B := by rw [v747052.Hom.w107827, h.v926054.w169061, h.v926054.w884161]; exact M.rel_map t _ _

theorem w035555 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ w919496.v510590 s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, w306537, w377411, w919496.w189959, add_comm] using hn

theorem w127237 (h : v747052.w088924 C)
    (hc : ∀ ι [Fintype ι], w919496.v510590 (L := M.Sub ι) (C ι) ⊆ C ι) : w788805
    (w924590.v376620 h.v956908 (fun A B => M.rel (h.v926054.app _ A) (h.v926054.app _ B)) (w607099 h)) where
  strict hAB := M.strict hAB
  fin := w306537 _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.v926054.app ι (A n)) (fun _ _ hmn => h.v926054.mono (hA hmn)) hb
        exact ⟨⟨B.1, (v747052.w088924.v674953 B).2 <| hc ι <| w035555
          (A := (h.v926054.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.v926054.app ι (A n)) (fun _ _ hmn => h.v926054.mono (hA hmn)) hb
        exact ⟨⟨B.1, (v747052.w088924.v674953 B).2 <| hc ι <| w035555
          (A := (h.v926054.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end w322504

end w357961
