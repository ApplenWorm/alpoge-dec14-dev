module

public import P.M84343
public import P.M24918

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w163961
open w357961 w357961.w080701 w883580.Field w004462

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem w611168 {h N : ℕ} [NeZero h] [NeZero N] {v v' : w778835 D (h ^ 2)} {y y' : w778835 D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := w961856.w048889 (w961856.w583152 (ZMod.val_lt (v j)) (y j).val_lt)
      (w961856.w583152 (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := w961856.w996979 hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q w166199 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (w166199 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem w541519 (X : w131897 → ∀ α, w778835 D (q α)) (Rx : w131897 → ∀ α, Γ α)
    (U : w131897 → ∀ α, w778835 D (w166199 α)) (V₀ : w131897 → ∀ _ : ι, w778835 D (h ^ 2)) (H : w131897 → ∀ _ : ι, w778835 D h)
    (Lt : w131897 → ∀ α, w778835 D (n α)) (Y₀ : w131897 → ∀ α, w778835 D (n α))
    (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H Lt))) Y₀))) :
    w369767 (fun ω α => (X ω α, w180815 (fun _ => h) n V₀ Y₀ ω α)) := by
  let w491099 : ∀ α, w778835 D (h ^ 2) → w778835 D (n α) → w778835 D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, w778835 D (q α)) × (∀ α, Γ α)) × (((∀ α, w778835 D (w166199 α)) × ((∀ _ : ι, w778835 D (h ^ 2)) ×
      ((∀ _ : ι, w778835 D h) × (∀ α, w778835 D (n α))))) × (∀ α, w778835 D (n α))) →
      (∀ α, w778835 D (q α) × w778835 D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, w778835 D (w166199 α)) ×
        ((∀ _ : ι, w778835 D h) × (∀ α, w778835 D (n α))))) := fun p =>
    (fun α => (p.1.1 α, w491099 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, w340883, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', w483201, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, w004599, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ w340883 α = w483201 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := w611168 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have w920957 : w340883 = w483201 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu w004599 hl hx w920957 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 w573381 (Equiv.ofBijective f hf))

theorem w308483 (b : Module.Basis D ℤ O) (π : O) (X : w131897 → ∀ α, w778835 D (q α)) (Rx : w131897 → ∀ α, Γ α)
    (U : w131897 → ∀ α, w778835 D (w166199 α)) (V₀ : w131897 → ∀ _ : ι, w778835 D (h ^ 2)) (H : w131897 → ∀ _ : ι, w778835 D h)
    (Lt : w131897 → ∀ α, w778835 D (n α)) (Y₀ : w131897 → ∀ α, w778835 D (n α))
    (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H Lt))) Y₀))) :
    w369767 (fun ω α => (w708559 b q w166199 (fun _ => h) n (fun _ => π) X U (w180815 (fun _ => h) n V₀ Y₀) ω α,
      U ω α - w909024 b (w166199 α) (π * w136914 b (w180815 (fun _ => h) n V₀ Y₀ ω α)),
      w180815 (fun _ => h) n V₀ Y₀ ω α)) := by
  let w491099 : ∀ α, w778835 D (h ^ 2) → w778835 D (n α) → w778835 D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, w778835 D (q α)) × (∀ α, Γ α)) × (((∀ α, w778835 D (w166199 α)) × ((∀ _ : ι, w778835 D (h ^ 2)) ×
      ((∀ _ : ι, w778835 D h) × (∀ α, w778835 D (n α))))) × (∀ α, w778835 D (n α))) →
      (∀ α, w778835 D (q α) × w778835 D (w166199 α) × w778835 D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, w778835 D h) × (∀ α, w778835 D (n α)))) := fun p =>
    (fun α => (p.1.1 α + w909024 b (q α) (π * w136914 b (w491099 α (p.2.1.2.1 α) (p.2.2 α))) -
        w909024 b (q α) (w136914 b (p.2.1.1 α)),
      p.2.1.1 α - w909024 b (w166199 α) (π * w136914 b (w491099 α (p.2.1.2.1 α) (p.2.2 α))),
      w491099 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, w340883, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', w483201, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, w004599, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ w340883 α = w483201 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, w094317, w679729⟩ := e
        obtain ⟨e1, e2⟩ := w611168 w679729
        rw [e1, e2] at eZ w094317
        have w012213 := sub_left_inj.1 w094317
        rw [w012213] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), w012213, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have w920957 : w340883 = w483201 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr w004599 hl hx hu w920957 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 w573381 (Equiv.ofBijective f hf))

end w883580.Field.w163961
