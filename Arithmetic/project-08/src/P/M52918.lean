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

theorem w922635 (𝒰 : Set (M.Sub Unit)) : w088924 fun ι _ => {A | v968609 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace w088924
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem v674953 (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : w088924 C)
include h

theorem w627219 : w520108 R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (v674953 ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (v674953 (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (v674953 (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (v674953 (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  w570603 := fun t A ⟨a, ha⟩ => (v674953 (Sub.v663963 t ⟨A, a⟩)).2 (h.comap t ha)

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

theorem v789748 : Set.range (h.v926054.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (v674953 A).2 hA⟩, rfl⟩⟩

theorem w634233 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : v968609 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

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
  bot ι _ := ⟨⊥, .bot ι, φ.w696044⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.w102243 A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.w107827 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.w169061 t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.w884161 t A⟩

theorem Hom.w146985 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : v968609 𝒰 ι B) :
    ∃ A, v968609 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.w110345 𝒱).w634233 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end v747052

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem w594361 (h : v747052.w088924 C) : v747052.w088924 fun ι _ => w919496.v510590 (L := M.Sub ι) (C ι) where
  bot ι _ := w919496.w897119 _ (h.bot ι)
  inf a b := w919496.w323846 (fun _ a _ b => h.inf a b) a b
  sup a b := w919496.w954965 (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (w922967 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.v663963 t, h.comap t hB, (w362001 t A B).trans_lt d⟩

theorem w607099 (h : v747052.w088924 C) :
    w433160 h.v956908 fun A B => M.rel (h.v926054.app _ A) (h.v926054.app _ B) where
  w644840 l := M.w644840 (h.v926054.mono l)
  w961613 A B := by rw [h.v926054.w102243, M.w961613]
  rel_add l l' := M.rel_add (h.v926054.mono l) (h.v926054.mono l')
  rel_map t A B := by rw [h.v926054.w107827, h.v926054.w169061, h.v926054.w884161, M.rel_map]

theorem w035555 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ w919496.v510590 s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [w903916, w903916, ← ENNReal.ofReal_add (w919496.w858848 ..) (w919496.w858848 ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [w919496.w640794, w919496.w189959]

theorem w127237 (h : v747052.w088924 C) (hc : ∀ ι [Fintype ι], w919496.v510590 (L := M.Sub ι) (C ι) ⊆ C ι) : w788805
    (w924590.v376620 h.v956908 (fun A B => M.rel (h.v926054.app _ A) (h.v926054.app _ B)) (w607099 h)) where
  strict e := M.strict e
  complete := w924590.w706256 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.w645728 (fun n => h.v926054.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.v789748.ge (hc ι (w035555 (fun n => h.v789748.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end w322504

end w357961
