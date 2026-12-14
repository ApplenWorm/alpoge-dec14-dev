module
public import P.M08446

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

attribute [local instance 2000] Pi.Function.module v747052.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : v556251)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def w966276 (κ : Type) : Set (Submodule O (κ → v405338 ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ w090307 ω T κ}

theorem w613183 {S : Submodule O (κ → v405338 ω T.W)} :
    S ∈ w966276 ω T κ ↔
      (S.restrictScalars ℤ).map (w415405 ω T.W κ : (κ → v405338 ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem w981600 : w520108 O (v405338 ω T.W) (w966276 ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → v405338 ω T.W)).restrictScalars ℤ ∈ w090307 ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (w882172 ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ w090307 ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (w882172 ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ w090307 ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (w882172 ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [w613183, w329985]
    exact T.map_mem _ ((w613183 ω T).mp hS)
  w570603 t S hS := by
    rw [w613183, w118811]
    exact T.w570603 _ ((w613183 ω T).mp hS)

def w084544 : v747052 O := v747052.v376620 (v405338 ω T.W) (w966276 ω T) (w981600 ω T)

def w335708 (A : (w822405 ω T).Sub κ) : Submodule O (κ → v405338 ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (w822405 ω T).W)) : Set (κ → (w822405 ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def w616030 (κ : Type) [Fintype κ] : (w084544 ω T).Sub κ ≃o (w822405 ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨w335708 ω T A, by
    change (w335708 ω T A).restrictScalars ℤ ∈ w090307 ω T κ
    have e : (w335708 ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def w915488 (f : ℕ) {κ : Type} [Fintype κ] (A B : (w084544 ω T).Sub κ) : ℝ≥0∞ :=
  w177363 ω T f (w616030 ω T κ A) (w616030 ω T κ B)

theorem w724818 (t : Matrix κ' κ O) (A : (w084544 ω T).Sub κ) :
    w426690 ω T κ' (w616030 ω T κ' (A.map t)) = w796711 T ω t (w426690 ω T κ (w616030 ω T κ A)) :=
  Subtype.ext (w329985 ω T.W t A.1)

theorem w517935 (t : Matrix κ' κ O) (B : (w084544 ω T).Sub κ') :
    w426690 ω T κ (w616030 ω T κ (B.v663963 t)) = w121190 T ω t (w426690 ω T κ' (w616030 ω T κ' B)) :=
  Subtype.ext (w118811 ω T.W t B.1)

theorem w590846 (f : ℕ) : w433160 (w084544 ω T) (w915488 ω T f) where
  w644840 h := (w158245 ω T f).w644840 ((w616030 ω T _).monotone h)
  w961613 A B := by
    rw [w915488, w915488, map_inf]
    exact (w158245 ω T f).w961613 _ _
  rel_add hCB hBA := (w158245 ω T f).rel_add ((w616030 ω T _).monotone hCB) ((w616030 ω T _).monotone hBA)
  rel_map t A B := by
    rw [w915488, w915488, w177363, w177363, map_sup, w037930, w724818, w517935, w796711, w121190, T.rel_map]

def w393868 (f : ℕ) : w924590 O := w924590.v376620 (w084544 ω T) (w915488 ω T f) (w590846 ω T f)

theorem w915205 (t : Matrix κ' κ ℤ) (S : Submodule O (κ → v405338 ω T.W)) :
    (S.map (v089970 (v405338 ω T.W) (tov129527 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (v089970 (v405338 ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, w337018]

theorem w066583 (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → v405338 ω T.W)) :
    (S.comap (v089970 (v405338 ω T.W) (tov129527 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (v089970 (v405338 ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, w337018]

theorem w787601 (t : Matrix κ' κ ℤ) (A : (w084544 ω T).Sub κ) :
    w616030 ω T κ' (A.map (tov129527 t)) = (w616030 ω T κ A).map t :=
  Subtype.ext (w915205 ω T t A.1)

theorem w498004 (t : Matrix κ' κ ℤ) (B : (w084544 ω T).Sub κ') :
    w616030 ω T κ (B.v663963 (tov129527 t)) = (w616030 ω T κ' B).v663963 t :=
  Subtype.ext (w066583 ω T t B.1)

theorem w585464 (A : (w084544 ω T).Sub κ) (B : (w084544 ω T).Sub κ') :
    w616030 ω T (κ ⊕ κ') (A.w530411 B) = (w616030 ω T κ A).w530411 (w616030 ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end w883580.Field
