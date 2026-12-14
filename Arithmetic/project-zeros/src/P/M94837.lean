module

public import P.M64843
public import P.M83032

@[expose] public section

namespace w920300.w842245.v628191

noncomputable section

variable {G : Type} [Group G]

structure w558414 (G : Type) [Group G] where
  E : Type
  [addCommGroup : AddCommGroup E]
  [module : Module ℂ E]
  [finiteDimensional : FiniteDimensional ℂ E]
  σ : Representation ℂ G E

attribute [instance] w558414.addCommGroup w558414.module w558414.finiteDimensional

theorem w873804 {V : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) (P : Fin 0 → w558414 G) :
    Nonempty (ρ.Equiv (w121098 fun j => (P j).σ)) :=
  ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (∀ j, (P j).E))
    fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

theorem w919891 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    Nonempty (ρ.Equiv (w121098 fun _ : Fin 1 => (w558414.mk V ρ).σ)) := by
  let e : V ≃ₗ[ℂ] (Fin 1 → V) :=
    { toFun := fun x _ => x
      invFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => by fin_cases j; rfl }
  exact ⟨Representation.Equiv.mk e fun _ => LinearMap.ext fun _ => funext fun _ => rfl⟩

theorem w945671 {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (ρ : Representation ℂ G V)
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) {k₁ k₂ : ℕ}
    (P₁ : Fin k₁ → w558414 G) (P₂ : Fin k₂ → w558414 G) (e : ρ.Equiv (ρ₁.prod ρ₂))
    (e₁ : ρ₁.Equiv (w121098 fun j => (P₁ j).σ)) (e₂ : ρ₂.Equiv (w121098 fun j => (P₂ j).σ)) :
    Nonempty (ρ.Equiv (w121098 fun j => (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ)) := by
  let L : V ≃ₗ[ℂ] ∀ j, (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).E :=
    e.toLinearEquiv ≪≫ₗ (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) ≪≫ₗ
      (LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm ≪≫ₗ
      (LinearEquiv.piCongrLeft ℂ (fun s => (Sum.elim P₁ P₂ s).E) finSumFinEquiv.symm).symm
  refine ⟨Representation.Equiv.mk L fun g => LinearMap.ext fun x => funext fun j => ?_⟩
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  have h₁ := Representation.IntertwiningMap.isIntertwining _ _ e₁.toIntertwiningMap g (e x).1
  have h₂ := Representation.IntertwiningMap.isIntertwining _ _ e₂.toIntertwiningMap g (e x).2
  change (LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm
      (e₁ (e (ρ g x)).1, e₂ (e (ρ g x)).2) (finSumFinEquiv.symm j) =
    (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ g
      ((LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm
        (e₁ (e x).1, e₂ (e x).2) (finSumFinEquiv.symm j))
  simp only [Representation.Equiv.coe_toIntertwiningMap] at h h₁ h₂
  have hp : (ρ₁.prod ρ₂) g (e x) = (ρ₁ g (e x).1, ρ₂ g (e x).2) := rfl
  rw [h, hp, h₁, h₂]
  generalize finSumFinEquiv.symm j = s
  rcases s with i | i <;> rfl

theorem w302418 [Fintype G] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ∃ (k : ℕ) (P : Fin k → w558414 G), (∀ j, (P j).σ.IsIrreducible) ∧
        Nonempty (ρ.Equiv (w121098 fun j => (P j).σ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Fin.elim0, fun j => j.elim0, w873804 ρ _⟩
  by_cases hirr : ρ.IsIrreducible
  · exact ⟨1, fun _ => w558414.mk V ρ, fun _ => hirr, w919891 ρ⟩
  obtain ⟨V₁, V₂, _, _, _, _, _, _, ρ₁, ρ₂, hd₁, hd₂, ⟨e⟩⟩ := w991132 ρ hirr
  obtain ⟨k₁, P₁, hi₁, ⟨e₁⟩⟩ := ih _ (hn ▸ hd₁) V₁ ρ₁ rfl
  obtain ⟨k₂, P₂, hi₂, ⟨e₂⟩⟩ := ih _ (hn ▸ hd₂) V₂ ρ₂ rfl
  refine ⟨k₁ + k₂, fun j => Sum.elim P₁ P₂ (finSumFinEquiv.symm j), fun j => ?_,
    w945671 ρ ρ₁ ρ₂ P₁ P₂ e e₁ e₂⟩
  show (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ.IsIrreducible
  generalize finSumFinEquiv.symm j = s
  rcases s with i | i
  exacts [hi₁ i, hi₂ i]

end

end w920300.w842245.v628191

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem w985761 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧ Nonempty (ρ.Equiv (w121098 σ)) := by
  obtain ⟨k, P, hirr, he⟩ := v628191.w302418 _ V ρ rfl
  exact ⟨k, fun j => (P j).E, fun j => inferInstance, fun j => inferInstance, fun j => inferInstance,
    fun j => (P j).σ, hirr, he⟩

end

end w920300.w842245
