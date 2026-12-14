import P.M05413
import P.M88256
import P.M71874
import P.M13733

namespace w277889

theorem System.v950055 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.w148789 s i).choose_spec.1.v950055 X.isOpen ξ hξ

theorem w864913 : w750862 := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.v983619 X.v950055 hf
  obtain ⟨G, h₁, h₂, h₃⟩ := w630919 (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := w742928 B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.w196662 X.v950055 hy hf) (System.w517870 X.v950055 hf) hC
    (System.w879734 X.v950055) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := w307082 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem w070694 : w913907 := w749980 w864913

end w277889
