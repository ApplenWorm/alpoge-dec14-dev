module
public import P.M06466

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

attribute [local instance 2000] Pi.Function.module v747052.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : v556251)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def w090307 (κ : Type) : Set (Submodule ℤ (κ → v405338 ω T.W)) :=
  {A | A.map (w415405 ω T.W κ : (κ → v405338 ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem w882172 : w520108 ℤ (v405338 ω T.W) (w090307 ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (w415405 ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [w676495]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [w028642]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  w570603 t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [w503156]
      exact T.w570603 _ hB.1
    · rw [Submodule.mem_comap, ← w028642]
      exact hB.2 a _ hx

def w822405 : v747052 ℤ := v747052.v376620 (v405338 ω T.W) (w090307 ω T) (w882172 ω T)

def w426690 (κ : Type) [Fintype κ] (A : (w822405 ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (w415405 ω T.W κ : (κ → v405338 ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem w147278 {A B : (w822405 ω T).Sub κ} : w426690 ω T κ A ≤ w426690 ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (w415405 ω T.W κ).injective _ _

theorem w632320 (A B : (w822405 ω T).Sub κ) : w426690 ω T κ (A ⊓ B) = w426690 ω T κ A ⊓ w426690 ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (w415405 ω T.W κ).injective)

theorem w037930 (A B : (w822405 ω T).Sub κ) : w426690 ω T κ (A ⊔ B) = w426690 ω T κ A ⊔ w426690 ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem w800124 (t : Matrix κ' κ ℤ) (A : (w822405 ω T).Sub κ) :
    w426690 ω T κ' (A.map t) = w796711 T ω (tov129527 t) (w426690 ω T κ A) :=
  Subtype.ext (w676495 ω T.W t A.1)

theorem w683194 (t : Matrix κ' κ ℤ) (B : (w822405 ω T).Sub κ') :
    w426690 ω T κ (B.v663963 t) = w121190 T ω (tov129527 t) (w426690 ω T κ' B) :=
  Subtype.ext (w503156 ω T.W t B.1)

theorem w380555 [DecidableEq ((κ ⊕ κ') × D)] (A : (w822405 ω T).Sub κ) (B : (w822405 ω T).Sub κ') :
    w426690 ω T (κ ⊕ κ') (A.w530411 B) =
      ((w426690 ω T κ A).w530411 (w426690 ω T κ' B)).map (w805286 (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (w731409 ω T.W A.1 B.1)

theorem w325472 [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (w426690 ω T κ) ↔ w937777 T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, w389584 ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((w415405 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → v405338 ω T.W))).map
        (w415405 ω T.W κ : (κ → v405338 ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((w415405 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → v405338 ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((w415405 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → v405338 ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((w415405 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → v405338 ω T.W)))).mpr
        ⟨v089970 T.W (v675756 ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (w415405 ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, w389584, LinearEquiv.apply_symm_apply]

end w883580.Field
