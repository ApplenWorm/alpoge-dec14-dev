module

public import P.M80787

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function
universe u

variable {R : Type} [CommRing R]

structure w356032 (M : v747052.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  w590146 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  w733396 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    ψ (B.v663963 t) = (ψ B).comap (v089970 F t)
  w378694 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (v089970 F t) ⊔ ψ (⊥ : M.Sub κ)

namespace w356032
variable {M : v747052.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : w356032 M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w484234 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B :=
  inf_eq_left.mp (by rw [← w590146, inf_eq_left.mpr h])

theorem w839921 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.v306500 (⊥ : M.Sub Unit), w733396, w603256, Submodule.comap_zero]

private theorem w590310 {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    P.ψ (s.inf A) = s.inf fun j => P.ψ (A j) :=
  map_finset_inf (⟨⟨P.ψ, P.w590146⟩, P.w839921⟩ : InfTopHom (M.Sub ι) _) s A

def v569334 : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem w644016 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.v569334 := by
  rw [← Sub.w263093 (ι := ι), Sub.v795506, w590310]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_const, w733396,
    Submodule.mem_comap, w491894]
  rfl

abbrev W : Type u := F ⧸ P.v569334

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.v569334.mkQ.compLeft α

theorem w358449 (α : Type) : Surjective (P.q α) :=
  (Submodule.mkQ_surjective P.v569334).comp_left

theorem w045470 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  simp [q, Submodule.Quotient.mk_eq_zero, w644016, funext_iff]

theorem w366369 (t : Matrix κ ι R) (v : ι → F) : P.q κ (v089970 F t v) = v089970 P.W t (P.q ι v) := by
  funext k
  simp [q, w830422, map_sum, map_smul]

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem w901496 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, w045470, sup_eq_left.mpr (P.w484234 bot_le)]

theorem w165535 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← Submodule.mem_comap, w901496]

theorem w615570 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B :=
  ⟨fun h => by simpa only [w901496] using Submodule.comap_mono (f := P.q ι) h, Submodule.map_mono⟩

theorem w793948 : P.φ (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr P.w045470.ge)

theorem w805526 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, w839921, Submodule.map_top, LinearMap.range_eq_top.mpr (P.w358449 ι)]

theorem w560282 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B :=
  Submodule.comap_injective_of_surjective (P.w358449 ι) (by simp [w901496, w590146])

theorem w429030 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.v663963 t) = (P.φ B).comap (v089970 P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.w358449 ι w
  simp only [Submodule.mem_comap, ← w366369, w165535, w733396]

theorem w680847 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (v089970 P.W t) := by
  refine le_antisymm ((Submodule.map_mono (P.w378694 t A)).trans ?_) ?_
  · have h : P.q κ ∘ₗ v089970 F t = v089970 P.W t ∘ₗ P.q ι := LinearMap.ext (P.w366369 t)
    rw [Submodule.map_sup, ← Submodule.map_comp, h, Submodule.map_comp]
    exact sup_le le_rfl (P.w793948.trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← w429030]
    exact Submodule.map_mono (P.w484234 (Sub.w122697.mp le_rfl))

theorem _root_.w357961.v982146.w012428 {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (w530411 A B).map (v089970 W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_sup, w925925, w015096, v834731]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩,
    fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

theorem w817991 (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have h : A ⊔ B = (A.w530411 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) :=
    Subtype.ext (by rw [Sub.v836936, Sub.v279948]; exact w012428 A.1 B.1)
  rw [h, w680847, Sub.w747032, w560282, w429030, w429030, w747602, w747602, w012428]
  rfl

theorem w627219 : w520108 R P.W fun α => Set.range fun A : M.Sub α => P.φ A := {
  bot_mem := fun _ _ => ⟨⊥, P.w793948⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ P.w560282 A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ P.w817991 A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ P.w680847 t A⟩
  w570603 := fun t _ ⟨B, hB⟩ => ⟨B.v663963 t, hB ▸ P.w429030 t B⟩ }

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

theorem v317923 : Surjective (P.hom.app ι) :=
  fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩

theorem w856469 {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B :=
  P.w615570

end w356032
end w357961.v982146
