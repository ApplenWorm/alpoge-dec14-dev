module
public import P.M85453
public import P.M95163
public import P.M11189
public import P.M97562
public import P.M70346

@[expose] public section

namespace w439130.w611278.v276569

open TensorProduct

theorem w509715 (h₁ : w478023)
    (h₂ : w178434) : w451126 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem w169788 (h₁ : w012751)
    (h₂ : w447302) : w976459 := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem w902200 (h₁ : w299601)
    (h₂ : w200825) : w019914 :=
  h₂ h₁

theorem w881600 (h₁ : w019914)
    (h₂ : w036881) (h₃ : w739634) : w338484 := by
  intro k A _ _ _ _ _ _ _ σ χ w875786 w108214 hch₁ w713276
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {w108214}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP w685455
    have hP1 : P.height = 1 := h₁ A w108214 P w713276 hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => w685455 (Submodule.subset_span hx)
    have h2 := w875786 P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {w108214}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    w713276 ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, w093242, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, w093242, hc0, hreg c w093242 hcF⟩

theorem w387624 (h₁ : w114641)
    (h₂ : w670605) : w601825 := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem w663918 (h₁ : w426840)
    (h₂ : w429173) (h₃ : w369555)
    (h₄ : w855300) : w551742 :=
  h₄ (h₃ h₁ h₂) h₂

theorem w349849 (h₁ : w140266) (h₂ : w761450)
    (h₃ : w243313) (h : w177872) : w441213 :=
  h h₁ h₂ h₃

theorem w558247 (h₁ : w441213) (h₂ : w601825) :
    w757383 := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end w439130.w611278.v276569
