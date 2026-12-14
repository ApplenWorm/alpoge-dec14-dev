module

public import P.M80787

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure w356032 (M : v747052.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  w590146 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  w733396 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.v663963 t) = (ψ B).comap (v089970 F t)
  w378694 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (v089970 F t) ⊔ ψ (⊥ : M.Sub κ)

namespace w356032
variable {M : v747052.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : w356032 M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w484234 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.w590146, inf_eq_left.2 h]

theorem w839921 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.v306500 (κ := ι) ⊥, P.w733396, w603256, Submodule.comap_zero]

def v569334 : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem w644016 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.v569334 := by
  rw [← Sub.w263093, Sub.v795506,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.w590146 P.w839921, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.w733396, Submodule.mem_comap, w491894]
  rfl

abbrev W : Type u := F ⧸ P.v569334

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.v569334.mkQ.compLeft α

theorem w358449 (α : Type) : Surjective (P.q α) := fun w => by
  choose v w573381 using fun i => P.v569334.mkQ_surjective (w i)
  exact ⟨v, funext w573381⟩

theorem w045470 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [w644016, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem w366369 (t : Matrix κ ι R) (v : ι → F) : P.q κ (v089970 F t v) = v089970 P.W t (P.q ι v) := by
  funext k
  change P.v569334.mkQ (v089970 F t v k) = _
  simp only [w830422, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem w901496 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, w045470, sup_eq_left.2 (P.w484234 bot_le)]

theorem w165535 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← w901496, Submodule.mem_comap]

theorem w615570 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, w901496]

theorem w793948 : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← w045470, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem w805526 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, w839921, Submodule.map_top, LinearMap.range_eq_top.2 (P.w358449 ι)]

theorem w560282 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.w358449 ι w
  simp only [Submodule.mem_inf, w165535, P.w590146]

theorem w429030 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.v663963 t) = (P.φ B).comap (v089970 P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.w358449 ι w
  simp only [Submodule.mem_comap, ← w366369, w165535, P.w733396]

theorem w680847 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (v089970 P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, w573381, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.w378694 t A w573381)
    rw [← w045470, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.w165535.2 ha, by rw [map_add, hz, add_zero, w366369]⟩
  · rw [Submodule.map_le_iff_le_comap, ← w429030, w615570]
    exact P.w484234 (Sub.w122697.1 le_rfl)

theorem _root_.w357961.v982146.w012428 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (w530411 A B).map (v089970 W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, w015096, v834731, w925925]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem w817991 (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.w530411 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (w012428 A.1 B.1)
  rw [e, w680847, Sub.w747032, w560282, w429030, w429030, w012428, w747602, w747602, w530411]

theorem w627219 : w520108 R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.w793948⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.w560282 A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.w817991 A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.w680847 t A⟩
  w570603 := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.v663963 t, P.w429030 t B⟩

def v452872 : v747052.{u} R := v747052.v376620 P.W _ P.w627219

def hom : M.Hom P.v452872 where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.w817991 A B)
      map_inf' A B := Subtype.ext (P.w560282 A B)
      map_top' := Subtype.ext P.w805526
      map_bot' := Subtype.ext P.w793948 }
  w169061 t A := Subtype.ext (P.w680847 t A)
  w884161 t B := Subtype.ext (P.w429030 t B)

theorem v317923 : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem w856469 {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.w615570

end w356032
end w357961.v982146
