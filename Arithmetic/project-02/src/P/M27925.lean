import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive w631766 (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) (G : Finset W) (D : v445937 K) :
    Submodule K W → v445937 K → ℝ → Prop
  | bot : w631766 L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : v445937 K} {r : ℝ} {w : W} {M : v445937 K} : w631766 L Ω B G D A c r →
      v155653 L Ω G A w M → w631766 L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem w140742 {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v w573381
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp w573381.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ w573381.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem w142031 : w847242 := by
  intro w862524 w381342 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D w477261
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, w631766 L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have w713276 : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, w056385, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have w997465 : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr w056385))
        intro v w573381
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem w573381 (A.smul_mem _ w056385), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := w140742 w997465
      rw [hsup, hA] at hr
      obtain ⟨c, r, w573381⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (w862524 L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 w477261 w997465
      exact ⟨_, _, hsup ▸ w573381.step hM⟩
  have hinv : ∀ {A c r}, w631766 L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      w631766 L Ω B G D A₀ c₀ r₀ ∧ v155653 L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step w573381 hs => exact Or.inr ⟨_, _, _, _, _, w573381, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, v155653 L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', w631766 L Ω B G D A c r →
      w631766 L Ω B G D A c' r' → w900565 L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨w900565.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := w140742 s₁.1
    have w367731 := w140742 s₂.1
    rw [← heq] at w367731
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (w862524 L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.v121055 w900565.rfl), ?_⟩
      rw [e, w900565.both hB (hM.v121055 w900565.rfl) (hM.v121055 w900565.rfl)]
    have w399561 : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have w400025 : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have w322517 : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have w813779 : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, w493011, w287017⟩ := SetLike.not_le_iff_exists.mp w322517
    obtain ⟨w188269, w684714, w794134⟩ := SetLike.not_le_iff_exists.mp w813779
    have w365056 : A₁ ⊔ K ∙ w188269 = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le w399561 ((Submodule.span_singleton_le_iff_mem _ _).mpr (w400025 w684714)))
      (by rw [w140742 w794134]; omega)
    have w863554 : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le w400025 ((Submodule.span_singleton_le_iff_mem _ _).mpr (w399561 w493011)))
      (by rw [w140742 w287017]; omega)
    have w028262 : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le w399561 w400025)
      (w365056 ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr w684714) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [w028262] at hdim
    have w276607 : u₁ ∉ A₁ ⊓ A₂ := fun h => w287017 h.2
    have w185828 : w188269 ∉ A₁ ⊓ A₂ := fun h => w794134 h.1
    have w821773 : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr w493011))
      (by rw [w140742 w276607]; omega)
    have w221389 : A₁ ⊓ A₂ ⊔ K ∙ w188269 = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr w684714))
      (by rw [w140742 w185828]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (w862524 L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 w477261 w276607
    obtain ⟨N₂, t₂⟩ := (w862524 L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) w188269).1 w477261 (by rw [w821773]; exact w794134)
    obtain ⟨N₃, t₃⟩ := (w862524 L Ω K t x ht hx W G (A₁ ⊓ A₂) w188269).1 w477261 w185828
    obtain ⟨N₄, t₄⟩ := (w862524 L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ w188269) u₁).1 w477261 (by rw [w221389]; exact w287017)
    obtain ⟨hS, hBe⟩ := w381342 L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ w188269 N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have w247127 := v₀.step t₁
    rw [w821773] at w247127
    have w187560 := v₀.step t₃
    rw [w221389] at w187560
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ w247127
    obtain ⟨w079641, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ w187560
    rw [w821773] at t₂
    rw [w221389] at t₄
    have m1 := (w862524 L Ω K t x ht hx W G A₁ w₁).2 M₁ w188269 N₂ s₁ t₂ w365056.symm
    have w066881 := (w862524 L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, w863554])
    have L1 : w900565 L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.v121055 w900565.rfl)
    have L2 : w900565 L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := w079641.add (w066881.v121055 w900565.rfl)
    have w556393 : w900565 L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := w900565.rfl.add (hS.v957874.v121055 w900565.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at w556393
    refine ⟨L1.trans (w556393.trans L2.symm), ?_⟩
    have w747348 : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := w900565.both hB (m1.v121055 w900565.rfl) (m1.v121055 w900565.rfl)
    have w583709 : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := w900565.both hB (w066881.v121055 w900565.rfl) (w066881.v121055 w900565.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := w900565.both hB hS.v957874 w900565.rfl
    rw [e1, e2, w747348, w583709]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr w652731 using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨w477261, ?_, ?_⟩⟩
  · rcases hinv (w652731 ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (w652731 (A ⊔ K ∙ w)) ((w652731 A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.v121055 (w900565.rfl : w900565 L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end w439130.w893729.w657597
