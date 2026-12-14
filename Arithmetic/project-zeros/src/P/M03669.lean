module

public import P.M91343
public import P.M24918

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701 w731463

variable {w : w178017} {sc : w816080} {g : w566519} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → v088177 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc (q α) (S α).w321324} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem w497863 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := w961856.w048889 (w961856.w583152 (ZMod.val_lt v) y.val_lt)
    (w961856.w583152 (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := w961856.w996979 hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem w192402 {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have w681963 := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact w961856.w583152 hb hx
  have := w961856.w048889 (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) w681963
  obtain ⟨h1, h2⟩ := w961856.w996979 hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem w541519 (ST : w621322 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α))
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :
    w369767 (fun ω α => (X ω α, w180815 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.w166199 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.w166199 α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, w340883, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', w483201, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, w004599, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ w340883 α = w483201 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := w497863 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have w920957 : w340883 = w483201 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu w004599 hl hx w920957 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 w573381 (Equiv.ofBijective f hf))

private theorem w308483 (ST : w621322 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α))
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :
    w369767 (fun ω α => (w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (w180815 (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.w166199 α)),
      w180815 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let w491099 : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.w166199 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.w166199 α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (w491099 α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (w491099 α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.w166199 α)),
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
        obtain ⟨e1, e2⟩ := w497863 w679729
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
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 w573381 (Equiv.ofBijective f hf))

private theorem w930982 (ST : w621322 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α))
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :
    w369767 (fun ω α => (X ω α, w205727 (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.w166199 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.w166199 α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, w340883, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', w483201, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, w920957, hy⟩ := he
      subst hr hu w920957 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := w192402 (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have w502788 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx w502788 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 w573381 (Equiv.ofBijective f hf))

theorem w494284 (ST : w621322 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α))
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :
    let w249891 := w180815 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U w249891
    let U₀ : w131897 → ∀ α, ZMod (ST.w166199 α) := fun ω α => U ω α - ((P * (w249891 ω α).val : ℕ) : ZMod (ST.w166199 α))
    w369767 (fun ω α => (Z ω α, U₀ ω α, w249891 ω α)) ∧ w369767 U₀ ∧
      (∀ α, w704569 (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, w249891 ω α))) ∧
      (∀ α, w369767 (v908891 (fun ω => X ω α) (fun ω => w249891 ω α))) ∧
      ∀ α, v780494 (fun ω => w136914 (fun ω => X ω α) ω ≠ w136914 (fun ω => Z ω α) ω + w136914 (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro w249891 Z U₀
  have hT : w369767 (fun ω α => (Z ω α, U₀ ω α, w249891 ω α)) := w308483 ST X Rx U V₀ H L Y₀ w573381
  have hXY : w369767 (fun ω α => (X ω α, w249891 ω α)) := w541519 ST X Rx U V₀ H L Y₀ w573381
  have w040044 : w369767 U := w063112.w812984 (w063112.w812984 (w063112.w949131 w573381))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (w249891 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, w708559]
    ring
  refine ⟨hT, ?_, ?_, fun α => (w834876.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.w166199 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.w166199 α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w063112.w812984 (w063112.w523873 hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, w094317, w679729⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (w249891 ω α).val : ℕ) : ZMod (ST.w166199 α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (w249891 ω' α).val : ℕ) : ZMod (ST.w166199 α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, w094317, w679729]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, w679729]
  · intro α
    have w410157 : w369767 (fun ω => Z ω α) := w063112.w812984 ((w834876.1 hT).1 α)
    have w072843 : w369767 (fun ω => U ω α) := (w834876.1 w040044).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have w190203 : (0 : ℝ) ≤ ST.w166199 α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.w166199 α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.w166199 α := ST.w161847 α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.w166199 α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 w190203
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.w166199 α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.w961481 α
    have hb := w961856.w444506 (P := (P : ℕ)) (Y := fun ω => w249891 ω α) w410157 w072843 (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem w842025 (ST : w621322 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α))
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :
    w369767 (w029214 ST V₀ H L) ∧ ∀ α, v780494 (fun ω => w359468 (fun _ => ST.h) ST.D (w180815 (fun _ => ST.h) ST.D V₀ Y₀)
      (w205727 (fun _ => ST.h) ST.D H L Y₀) ω α ≠ w029214 ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : w369767 (v908891 U (v908891 V₀ (v908891 H L))) := w063112.w812984 (w063112.w949131 w573381)
  refine ⟨w961856.w514835 hG, fun α => ?_⟩
  have w121660 : w369767 H := w063112.w812984 (w063112.w949131 (w063112.w949131 hG))
  have hH : w369767 (fun ω => H ω α) := (w834876.1 w121660).1 α
  have hb := w961856.w924853 (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem w336579 (ST : w621322 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α))
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)))
    (w008238 : w328301)
    (w504167 : w205776 w008238 (w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀)) =
      w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀))
    (w372342 : w205776 w008238 U = U) (w485397 : w205776 w008238 (w205727 (fun _ => ST.h) ST.D H L Y₀) = w205727 (fun _ => ST.h) ST.D H L Y₀)
    (w943716 : w205776 w008238 (w180815 (fun _ => ST.h) ST.D V₀ Y₀) =
      w359468 (fun _ => ST.h) ST.D (w180815 (fun _ => ST.h) ST.D V₀ Y₀) (w205727 (fun _ => ST.h) ST.D H L Y₀)) :
    w369767 (fun ω α => (X ω α, w205727 (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, v780494 (fun ω => w205776 w008238 X ω α ≠ v156606 (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((w205727 (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨w930982 ST X Rx U V₀ H L Y₀ w573381, fun α => ?_⟩
  have w742452 : w369767 (fun ω => w180815 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    w063112.w949131 ((w834876.1 (w541519 ST X Rx U V₀ H L Y₀ w573381)).1 α)
  set w249891 := w180815 (fun _ => ST.h) ST.D V₀ Y₀ with w082042
  set W := w205727 (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U w249891 with w512847
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (w249891 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [w512847]
    simp only [w708559]
    ring
  have hX' : ∀ ω, w205776 w008238 X ω α = X ω α + (((P : ℕ) * (w249891 ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (w249891 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (w008238.1.symm ω) α = Z ω α := congrFun (congrFun w504167 ω) α
    have w094317 : U (w008238.1.symm ω) α = U ω α := congrFun (congrFun w372342 ω) α
    have w679729 : w249891 (w008238.1.symm ω) α = w249891 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun w943716 ω) α
    show X (w008238.1.symm ω) α = _
    rw [k (w008238.1.symm ω), eZ, w094317, w679729, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := w961856.w276707 (X := fun ω => X ω α) (X' := fun ω => w205776 w008238 X ω α)
    (W := fun ω => W ω α) w742452 hX' hM
  convert hb using 6
  push_cast
  ring

end w883580
