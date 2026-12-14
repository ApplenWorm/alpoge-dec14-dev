import P.M33794
import P.M19748

section

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : w982096}

def w480440 {A : w667230 K} {B : w667230 F} (φ : w316265 A →+ w316265 B) :
    Prop :=
  ∃ f : pullback A.X.hom (w894328 (algebraMap K w456366)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ w894328 (algebraMap F w456366) ∧
    ∀ (P : w316265 A) (s : Spec (.of w456366) ⟶ pullback A.X.hom
      (w894328 (algebraMap K w456366))),
      s ≫ pullback.fst _ _ = P.v036027 → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).v036027 = s ≫ f

structure w573247 {A B : w667230 K} (φ : w316265 A →+ w316265 B) : Prop where
  alg : w480440 φ
  smul : ∀ (g : w558530 K) P, φ (g • P) = g • φ P

attribute [instance] w922753.prime

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : w982096}

def w404617 : Prop :=
  ∀ (K : w982096) (X : w667230 K) (U : X.X.left.Opens) (t : Fin (w997497 X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (w997497 X) → ℂ) →+ w765524 X σ), w420814 t u →
    ∃ v : (Fin (w997497 X) → ℂ) →+ w765524 X τ, w420814 t v

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : w982096}

theorem w636912 {A : w667230 K} {B : w667230 F}
    {φ : w316265 A →+ w316265 B} : w480440 φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (w894328 (algebraMap K w456366)) ≫ w894328
      (algebraMap F w456366))
      ⟶ B.X, ∀ (P : w316265 A) (s : w475538 (algebraMap F w456366) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.v036027 → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).w361092 = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : w982096}

theorem w096549 (A : w667230 K) : w480440 (AddMonoidHom.id (w316265 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem w480440.comp {A : w667230 K} {B : w667230 F} {C : w667230 M}
    {ψ : w316265 B →+ w316265 C}
    {φ : w316265 A →+ w316265 B} (hψ : w480440 ψ) (hφ : w480440 φ) :
      w480440 (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem w480440.add {A : w667230 K} {B : w667230 F}
    {φ ψ : w316265 A →+ w316265 B} (hφ : w480440 φ)
    (hψ : w480440 ψ) : w480440 (φ + ψ) := by
  rw [w636912] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem w480440.v480196 {A : w667230 K} {B : w667230 F}
    {φ : w316265 A →+ w316265 B} (hφ : w480440 φ) :
    w480440 (-φ) := by
  rw [w636912] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end w403962.w864268

end

end

namespace w403962.w864268

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem w768370 [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, w028781 o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    w028781 (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := w028781.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (w028781.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end w403962.w864268
