import P.M94441

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803

theorem w735269 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B := by
  show w682678.real {ω | A ω ∨ B ω} ≤ w682678.real {ω | A ω} + w682678.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem w217514 : w623570 := by
  intro σ _ _ q _ Z Z' E p π h w512847
  refine ⟨h.1, ?_⟩
  refine (w016296.w344807 (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((w735269 _ _).trans (add_le_add h.2 w512847))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem w457309 : w048154 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.v908891 (w080701.Loc.v361912 hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.w205776 g, (w080701.w428642 g hA).le.trans h.2⟩

theorem w977626 : w525532 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs w512847
  refine ⟨h.1.comp (w080701.w904530 Φ hs), ?_⟩
  refine (w016296.w344807 fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun w713276 => hcon ⟨α, w713276⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (w512847 ω)) β)

theorem w255640 : w026749 := by
  intro σ _ _ q _ Z E p α γ β χ h w713276 hu
  have w512847 : ∀ ω, w016296.w474792 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (w519805 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [w016296.w474792, w519805]
    · simp [w016296.w474792, w519805, Function.update_apply, hδ]
  have H := w977626 q Z E p (w519805 Z α γ β χ) _ h (w016296.w423247 w713276 hu _) w512847
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => w016296.w474792 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [w016296.w474792]
    · simp [w016296.w474792, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem w712375 : w183959 := by
  intro σ _ _ q _ Z E' p α γ β χ w713276 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have w105913 : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have w512847 : ∀ ω, w016296.w474792 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (w519805 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [w016296.w474792, w519805, Function.update_apply, w713276.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [w016296.w474792, w519805, Function.update_apply, hδ]
  refine ⟨fun δ ω => w016296.w474792 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    w977626 q (w519805 Z α γ β χ) E' p Z _ h (w016296.w423247 w713276 w105913 _) w512847, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [w016296.w474792, Function.update_apply, w713276.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [w016296.w474792, Function.update_apply, hδ]

theorem w520186 : w595599 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact w977626 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end w439130.E.v973332
