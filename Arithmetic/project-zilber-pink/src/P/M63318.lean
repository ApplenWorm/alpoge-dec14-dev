module
public import P.M26888
public import P.M07382

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w696642
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w563005 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 (fun o γ => X γ o)) (w785716 : κ → ν)
    (hinj : Function.Injective w785716) (w579418 : ∀ α, Λ.part (w785716 α) = 0) (hft : ∀ α, K.w677233 (w340002 (w785716 α)))
    (X₀ : ∀ α, w131897 → w778835 w.D (w340002 (w785716 α))) (w640087 : w369767 (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    w530770 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) fun α => X (w785716 α))) =
      w530770 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) X₀)) := by
  classical
  have w982099 : ∀ γ, w369767 (X γ) := (w834876.1 hX).1
  let S := {γ : ν // γ ∉ Set.range w785716}
  let f : (∀ γ, w778835 w.D (w340002 γ)) → (∀ γ : S, w778835 w.D (w340002 γ.1)) × (∀ α, w778835 w.D (w340002 (w785716 α))) :=
    fun x => (fun γ => x γ.1, fun α => x (w785716 α))
  have hcast : ∀ (b : ∀ α, w778835 w.D (w340002 (w785716 α))) (α α' : κ) (e : w785716 α' = w785716 α),
      cast (congrArg (fun γ => w778835 w.D (w340002 γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range w785716
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range w785716 then
          cast (congrArg (fun γ => w778835 w.D (w340002 γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : w785716 α ∈ Set.range w785716 := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let w772004 := Equiv.ofBijective f hf
  have hAB : w369767 (v908891 (fun o (γ : S) => X γ.1 o) (fun o α => X (w785716 α) o)) :=
    w063112.w523873 hX w772004
  let e2 := (w772004.prodCongr (Equiv.refl (∀ α, w778835 w.D (w340002 (w785716 α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have w586140 : w369767 (v908891 (v908891 (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (w785716 α) o)) :=
    w063112.w523873 w640087 e2
  obtain ⟨k, w976842, w892758⟩ := w369767.w058781 hAB (w369767.v206528 w586140)
  have hoff : ∀ γ, γ ∉ Set.range w785716 → w205776 k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun w976842 o) ⟨γ, h⟩
  have w661649 : ∀ α, w205776 k (X (w785716 α)) = X₀ α := fun α => funext fun o => congrFun (congrFun w892758 o) α
  have w167635 : k • Λ.v749107 X = Λ.v749107 X := by
    rw [w864223.w827110 Λ X (fun γ => w205776 k (X γ)) w982099 k (fun γ => rfl)]
    unfold w178017.w889322.v749107
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range w785716
    · obtain ⟨α, rfl⟩ := h
      simp [w579418 α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have w765456 : k • K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) (fun α => X (w785716 α)) =
      K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) X₀ := by
    unfold w178017.w613840.w978769
    rw [w093033]
    congr 1
    funext α
    rw [(K.U.w277285 α _ _ _).eqv k _ (w982099 (w785716 α)), w661649 α]
  have w418967 : ∀ y : w.W.M.F, w.w420401 p (k • y) = k • w.w420401 p y := fun y => v166225.w925127 _ _ k y
  rw [← w446982 k (w.w420401 p (Λ.v749107 X)), ← w418967, ← w418967, w167635, w765456]

end w883580.Field.v690086.w993584.w696642
