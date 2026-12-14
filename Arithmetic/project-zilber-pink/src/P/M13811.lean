module
public import P.M70976

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w323032.w122264
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : w178017 L} {sc : w816080} {g : w566519} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]

variable {c₂ cF : ℕ} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {w056814 : ℝ}
  {w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem w511693 (K : w446630 w c₂ cF sc g w465045 σ p κ) (hK : K.w702867 w340002 a) (hX : w369767 fun o γ => X γ o)
    (w886503 : w750388 x y hxy X a τ w056814 w696289) {o : ℝ} (Λ : w.w889322 sc ν w340002 a o) (X' : w131897 → w778835 w.D (w340002 x)) (hX' : w369767 X') :
    w.w937997 sc w696289.a (fun α => α.elim (w.w623945 1 X') fun γ => w.w623945 1 (w696289.U γ))
      (Λ.v749107 (Function.update X x X')) := by
  have hω : w.w231743 sc.ω := K.w654594.2.2.1.w131364
  obtain ⟨-, -, -, -, -, w126757, w723382, w873088⟩ := w886503
  have hXm : ∀ γ, w369767 (X γ) := (w834876.mp hX).1
  have hU : ∀ γ, w369767 (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := w883580.Field.v690086.w178017.w937997.v182645 w hω (w585325 x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.w657814 hU)
  simp only [Equiv.symm_symm] at h2
  have ha : w696289.a = fun i => a (w585325 x y hxy i.1, i.2) := funext w873088
  have hV : (fun α : Option (w130799 x y ⊕ Unit) => α.elim (w.w623945 1 X') fun γ => w.w623945 1 (w696289.U γ)) =
      fun β => w.w623945 1 (Function.update X x X' (w585325 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [w585325]
    · simp [w585325, w723382, Function.update_of_ne γ.2.1]
    · cases u; simp [w585325, w126757, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem w790380 (K : w446630 w c₂ cF sc g w465045 σ p κ) (hK : K.w702867 w340002 a) (hX : w369767 fun o γ => X γ o)
    (w886503 : w750388 x y hxy X a τ w056814 w696289) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.w889322 sc ν w340002 a' o') :
    w.w937997 sc (w696289.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) w696289.V (Λ'.v749107 X) := by
  have hω : w.w231743 sc.ω := K.w654594.2.2.1.w131364
  obtain ⟨-, -, w681511, -, -, w126757, w723382, w873088⟩ := w886503
  have hXm : ∀ γ, w369767 (X γ) := (w834876.mp hX).1
  have hs : ∀ i, w849085 sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := w883580.Field.v690086.w178017.w937997.v182645 w hω (w585325 x y hxy).symm hs (Λ'.w657814 hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : w696289.V = fun β => w.w623945 1 (X (w585325 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [w646399.V, w585325, w681511]
    · simp [w646399.V, w585325, w723382]
    · cases u; simp [w646399.V, w585325, w126757]
  have hinj : Function.Injective
      (fun j : Option (w130799 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (w585325 x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((w585325 x y hxy).injective h.1) h.2
  have ha : w696289.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (w585325 x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have w221939 := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at w221939
    simp only [Function.comp_apply, w873088]
    rw [w221939]
    rfl
  rw [ha, hV]
  exact h2

end w883580.Field.v690086.w993584.w323032.w122264
