module

public import P.M55825
public import P.M09104
public import P.M97638

@[expose] public section

namespace w920300

open scoped Classical

open Module

theorem w298179 {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : w301290 τ) (w363334 : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (w539986 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = w376962 S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (w949700.w648953 τ A) := w949700.w636462 τ w539986
  have htop : ⨆ χ, w949700.w648953 τ A χ = ⊤ := w949700.w998547 τ w539986
  letI : Fintype {χ : A → ℂ // w949700.w648953 τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // w949700.w648953 τ A χ ≠ ⊥} := w949700.v670625 τ hA
  set V : {χ : A → ℂ // w949700.w648953 τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => w949700.w648953 τ A i.1
  have w589273 : iSupIndep V := hind.comp Subtype.val_injective
  have w262535 : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (w949700.w648953 τ A)
  have w890727 : ∀ (g : H) (i : {χ : A → ℂ // w949700.w648953 τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v w573381 => w949700.w018624 τ hA g i.1 v w573381
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // w949700.w648953 τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans w262535)
  have w592256 : ∀ i, ∃ x : H, x • i₀ = i :=
    w999115.w284388 V w589273 τ w890727 i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    w999115.w458663 V τ w890727 i₀, ?_,
    w999115.w807471 V w589273 w262535 τ w890727 i₀ w592256⟩
  intro hS
  apply hnc
  have w264725 : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := w592256 i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have w573381 : v ∈ ⨆ i, V i := w262535 ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [w264725 i]) (le_iSup V i₀)] at w573381
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply w363334
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (w949700.w781321 τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end w920300
